import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0006
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,3769,11,0),[(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15109928390886920),(-5439393586742557,0),(0,2152720621883097)]),((15,3769,12,0),[(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15109927670310979),(-5439393586742557,0),(0,2152720621883097)]),((15,3844,0,0),[(16506554754733027,17685594380071100),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-8402494807878462),(6996342021120065,7534522176590839),(-13370927165748526,-10878787173485114),(9742742277977889,11463463212084801),(-5439393586742557,-2410072157261735),(2152720621883097,3736975281521279)]),((15,3954,2,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(11121672426284697,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,3,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10768673802307934,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,4,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10213189015628952),(-16318180760227671,-10878787173485114),(9869063563782019,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,5,0),[(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15548809578893727),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,6,0),[(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15514286785590156),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,7,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16157080876661135),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((15,3954,8,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16132998508157719),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L3769S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3769S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3769S0O0.localLedger at h
  simp at h
theorem linksP15L3769S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3769S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3769S1O0.localLedger at h
  simp at h
theorem linksP15L3769S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3769S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3769S2O0.localLedger at h
  simp at h
theorem linksP15L3769S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3769S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3769S3O0.localLedger at h
  simp at h
theorem linksP15L3769S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3769S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3769S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L3769S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3769S12O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3769S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L3844S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3844S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3844S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L3954S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S0O0.localLedger at h
  simp at h
theorem linksP15L3954S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S1O0.localLedger at h
  simp at h
theorem linksP15L3954S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L3954S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L3954S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L3954S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L3954S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L3954S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L3954S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L3954S8O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L3954S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0006
