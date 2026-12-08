import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0007
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,1007,1,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,-3767261088295421),(-21586338842226316,-16318180760227671),(-7721257269812309,-4305441243766195),(-8159090380113836,-5439393586742557),(0,3476157775869416)]),((2,1007,3,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-1125547545207778),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1025,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-1614540466412324,-1076360310941549),(-19037877553598949,-16318180760227671),(-4305441243766195,-2297846778003305),(-8159090380113836,-5439393586742557),(0,3933967773254047)]),((2,1025,1,0),[(56593902016227524,58951981266903670),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,-891100957245976),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1025,2,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8499868396429736,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1025,4,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8084543556489867,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1025,5,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8576535514758270,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1025,6,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8308948198146544,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1031,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-4305441243766195,-1994850359681341),(-8159090380113836,-5439393586742557),(0,4007048585127314)]),((2,1031,2,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-7967832592002576,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1031,3,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-7631615461101306,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1031,4,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-7281057427834608,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1740,0,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-5979886790981948),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(0,538180155470774)]),((2,1740,1,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-5811436312247603),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(0,538180155470774)]),((2,1740,2,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4649268377173809),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,1740,4,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6344765550487744),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L1007S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1007S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1007S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L1007S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1007S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1007S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L1025S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1025S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1025S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L1025S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1025S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1025S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L1025S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1025S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1025S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L1025S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1025S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1025S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L1025S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1025S5O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1025S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L1025S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1025S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1025S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L1031S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1031S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1031S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L1031S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1031S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1031S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP2L1031S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1031S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1031S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP2L1031S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1031S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1031S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP2L1740S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1740S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1740S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP2L1740S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1740S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1740S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP2L1740S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1740S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1740S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP2L1740S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1740S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1740S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0007
