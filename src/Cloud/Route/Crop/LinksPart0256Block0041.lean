import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0041
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12799,8,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-11615282798115193,-10763603109415486),(-17678029156913310,-16318180760227671),(-15845318652024457,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-1396029415372008)]),((256,12799,9,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15857719043382444,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-342672050175187)]),((256,12808,8,0),[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-27576441238315)]),((256,12871,0,0),[(66026219018932111,70742377520284405),(153864671106618575,155633230544625685),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-12262625885097785,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9726297293866553),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,12871,5,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-12217953779673972,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,12871,6,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12719038685734021,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9100005832982141),(-2719696793371279,0),(-4305441243766195,0)]),((256,12874,0,0),[(66026219018932111,70742377520284405),(153864671106618575,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11301783264886261,-10763603109415486),(-16318180760227671,-14958332363542032),(-15069044353181680,-13700507792238902),(-4079545190056918,-2719696793371279),(-2152720621883098,-1165157604650427)]),((256,12874,2,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12911487225586757,-10763603109415486),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-259005977737749)]),((256,12874,3,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-11763500225019628,-10763603109415486),(-13598483966856393,-12238635570170754),(-14170502728775347,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-1098562696816514)]),((256,12874,5,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-604563213978)]),((256,12884,0,0),[(66026219018932111,70742377520284405),(153864671106618575,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11301783264886261,-10763603109415486),(-14958332363542032,-13598483966856393),(-16629895426852283,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2166516048261658)]),((256,12884,1,0),[(66026219018932111,70742377520284405),(153864671106618575,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11301783264886261,-10763603109415486),(-16318180760227671,-14958332363542032),(-16831477266749327,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2160472577849697)]),((256,12884,2,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17141123880425051,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((256,12884,5,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12874139054020959,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-251083245273279)]),((256,12884,6,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12874137612869078,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-211911296002380)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12799S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12799S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12799S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12799S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12799S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12799S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12808S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12808S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12808S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12871S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12871S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12871S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L12871S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12871S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12871S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L12871S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12871S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12871S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L12874S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12874S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12874S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L12874S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12874S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12874S1O0.localLedger at h
  simp at h
theorem linksP256L12874S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12874S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12874S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L12874S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12874S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12874S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L12874S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12874S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12874S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L12884S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12884S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12884S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L12884S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12884S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12884S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L12884S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12884S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12884S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L12884S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12884S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12884S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L12884S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12884S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12884S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0041
