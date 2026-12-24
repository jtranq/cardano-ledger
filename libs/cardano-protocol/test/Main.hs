{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}

module Main where

import qualified Cardano.Crypto.KES as KES
import Cardano.Crypto.Seed (mkSeedFromBytes)
import Cardano.Ledger.BaseTypes (natVersion)
import Cardano.Ledger.Binary (decodeFull', serialize')
import Cardano.Protocol.Crypto (Crypto (KES), StandardCrypto)
import qualified Cardano.Protocol.Leios.BlockHeader as Leios
import qualified Cardano.Protocol.Praos.BlockHeader as Praos
import qualified Cardano.Protocol.TPraos.BlockHeader as TPraos
import qualified Data.ByteString as BS
import Data.Either (isLeft)
import Data.Proxy (Proxy (..))
import Test.Cardano.Ledger.Binary (decoderEquivalenceSpec)
import Test.Cardano.Ledger.Binary.RoundTrip (roundTripCborSpec)
import Test.Cardano.Ledger.Common
import Test.Cardano.Protocol.Leios.BlockHeader.Arbitrary ()
import Test.Cardano.Protocol.Praos.BlockHeader.Arbitrary ()
import Test.Cardano.Protocol.TPraos.BlockHeader.Arbitrary ()

main :: IO ()
main =
  ledgerTestMain $ do
    describe "Private Praos commitment" $ do
      it "preserves the legacy fields and rejects malformed extensions" $
        property $ \body root ->
          let legacy = (body :: Praos.HeaderBody StandardCrypto) {Praos.hbCommitment = Nothing}
              version = natVersion @10
              ten = serialize' version legacy
              eleven = serialize' version legacy {Praos.hbCommitment = Just root}
              fields = BS.tail ten
              prefix = BS.cons 0x8b fields
              decodeBody = decodeFull' @(Praos.HeaderBody StandardCrypto) version
           in conjoin
                [ BS.head ten === 0x8a
                , eleven === prefix <> serialize' version root
                , property (isLeft (decodeBody prefix))
                , property (isLeft (decodeBody (BS.snoc prefix 0xf6)))
                , property (isLeft (decodeBody (prefix <> BS.pack [0x58, 31] <> BS.replicate 31 0)))
                , property (isLeft (decodeBody (BS.cons 0x8c (BS.snoc (BS.tail eleven) 0xf6))))
                ]
      it "binds the digest and its presence to the KES signature" $
        property $ \body root replacement ->
          let original = (body :: Praos.HeaderBody StandardCrypto) {Praos.hbCommitment = Just root}
              size = fromIntegral (KES.seedSizeKES (Proxy @(KES StandardCrypto)))
              signingKey = KES.unsoundPureGenKeyKES @(KES StandardCrypto) (mkSeedFromBytes (BS.replicate size 7))
              key = KES.unsoundPureDeriveVerKeyKES @(KES StandardCrypto) signingKey
              signature = KES.unsoundPureSignedKES () 0 original signingKey
              check b = KES.verifySignedKES () key 0 b signature
           in root /= replacement ==>
                conjoin
                  [ counterexample "original" (check original == Right ())
                  , counterexample "missing" (isLeft (check original {Praos.hbCommitment = Nothing}))
                  , counterexample "replaced" (isLeft (check original {Praos.hbCommitment = Just replacement}))
                  ]
    describe "RoundTrip" $ do
      roundTripCborSpec @(TPraos.BHBody StandardCrypto)
      roundTripCborSpec @(TPraos.BHeader StandardCrypto)
      roundTripCborSpec @(Praos.HeaderBody StandardCrypto)
      roundTripCborSpec @(Praos.Header StandardCrypto)
      roundTripCborSpec @(Leios.HeaderBody StandardCrypto)
      roundTripCborSpec @(Leios.Header StandardCrypto)
    describe "DecCBOR instances equivalence" $ do
      decoderEquivalenceSpec @(TPraos.BHeader StandardCrypto) (natVersion @2) (natVersion @6)
      decoderEquivalenceSpec @(Praos.Header StandardCrypto) (natVersion @7) (natVersion @11)
      decoderEquivalenceSpec @(Leios.Header StandardCrypto) (natVersion @12) maxBound
