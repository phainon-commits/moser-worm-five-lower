import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0010
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,645,17,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12676570101535886),(12916323731298582,15134444546106444),(-14520310642488111,-10878787173485114),(16145404664123228,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((527,645,18,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12676570101535886),(12916323731298582,15134444546106444),(-14520310642488111,-10878787173485114),(16145404664123228,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,646,2,0),[(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12618903129603274),(-19037877553598949,-16318180760227671),(16145404664123228,16616618094574855),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,656,1,0),[(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,7516377611530217),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(16145404664123228,16414494741858615),(-6799241983428197,-5439393586742557),(2375768419044039,4305441243766194)]),((527,656,2,0),[(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13958263570720093),(10763603109415485,11354798198547785),(-14650048899401519,-13598483966856393),(16145404664123228,16531984288649487),(-6227298701838996,-5439393586742557),(2753662941760906,3949765680170923)]),((527,656,3,0),[(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(8925238785554431,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,656,4,0),[(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(8821500349721788,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,656,6,0),[(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(10763603109415485,12205338656685752),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,656,9,0),[(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-13598483966856393,-12238635570170754),(8717761913889144,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L645S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L645S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L645S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L645S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L646S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L646S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L646S0O0.localLedger at h
  simp at h
theorem linksP527L646S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L646S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L646S1O0.localLedger at h
  simp at h
theorem linksP527L646S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L646S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L646S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L646S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L646S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L646S3O0.localLedger at h
  simp at h
theorem linksP527L646S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L646S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L646S4O0.localLedger at h
  simp at h
theorem linksP527L646S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L646S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L646S5O0.localLedger at h
  simp at h
theorem linksP527L646S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L646S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L646S6O0.localLedger at h
  simp at h
theorem linksP527L656S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S0O0.localLedger at h
  simp at h
theorem linksP527L656S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L656S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L656S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L656S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L656S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L656S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0010
