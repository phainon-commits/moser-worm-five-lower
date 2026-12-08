import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0042
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12884,7,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-16938514499237027,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((256,12884,8,0),[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-16877078915136230,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((256,12919,14,0),[(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-13371683049909983),(-5439393586742557,-2719696793371279),(-2152720621883098,-215329708263540)]),((256,12919,16,0),[(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9657882211207242),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,13016,0,0),[(71921417145622478,73100456770960552),(155633230544625685,156075370404127462),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-7534522176590841,-7265432098855454),(-16318180760227671,-14958332363542032),(-13812842699040271,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-329055326629840)]),((256,13016,1,0),[(70742377520284405,73100456770960552),(155633230544625685,156517510263629240),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2364363863635656)]),((256,13016,2,0),[(70742377520284405,73100456770960552),(155633230544625685,156517510263629240),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-14454276342735813,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-854668637700399)]),((256,13016,3,0),[(70742377520284405,73100456770960552),(155633230544625685,156517510263629240),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-14327869308394778,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-923164424865032)]),((256,13077,0,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-10878787173485114,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-4305441243766195,-248832166035534)]),((256,13077,1,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-16546837520508525,-12916323731298583),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((256,13077,2,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-16367999219017673,-12916323731298583),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((256,13077,3,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-15363370081213060,-12916323731298583),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((256,13077,4,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-16546837520508525,-12916323731298583),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((256,13081,15,0),[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12884S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12884S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12884S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12884S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12884S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12884S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12919S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12919S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12919S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12919S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12919S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12919S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L13016S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13016S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13016S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L13016S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13016S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13016S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L13016S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13016S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13016S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L13016S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13016S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13016S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L13077S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13077S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13077S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L13077S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13077S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13077S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L13077S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13077S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13077S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L13077S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13077S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13077S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L13077S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13077S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13077S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L13081S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13081S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13081S14O0.localLedger at h
  simp at h
theorem linksP256L13081S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13081S15O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13081S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L13081S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L13081S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L13081S16O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0042
