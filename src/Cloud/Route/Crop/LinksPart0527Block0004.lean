import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0004
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,442,6,0),[(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10377364317309027),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,7338167394565308)]),((527,462,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9855544117988624),(-10878787173485114,-5439393586742557),(11301783264886259,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,462,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9334700299067435),(-10878787173485114,-5439393586742557),(10763603109415485,11301783264886259),(-10227730958681746,-5439393586742557),(0,4305441243766194)]),((527,477,0,0),[(0,1179039625338073),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-8159090380113836,-5439393586742557),(11327066112906347,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,482,0,0),[(2358079250676146,3537118876014219),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-8159090380113836,-6799241983428197),(11275148616402020,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,497,0,0),[(0,2358079250676146),(309940041510746038,310382181370247816),(0,3537118876014220),(-18740192140245550,-17678029156913310),(10225422953944710,10494513031680097),(-10878787173485114,-9816180495517584),(12647233653563194,12916323731298582),(-4402902022006254,-2719696793371279),(3408340050664679,4305441243766194)]),((527,497,1,0),[(0,2358079250676146),(309497901651244261,309940041510746038),(0,3537118876014220),(-18462298425958579,-17678029156913310),(10225422953944710,10494513031680097),(-10878787173485114,-10093363001351400),(12647233653563194,12916323731298582),(-3988668854616060,-2719696793371279),(3639208258506558,4305441243766194)]),((527,530,8,0),[(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-11091479573806865),(9687242798473936,10763603109415485),(-10552137849920200,-8159090380113836),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(424083440495178,4305441243766194)]),((527,549,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5565598139244345),(8610882487532388,10200124973829876),(-8030576021435161,-5439393586742557),(12378143575827807,12916323731298582),(-5439393586742557,0),(642957661809444,4305441243766194)]),((527,549,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-6503143098151527),(8610882487532388,9624475590035320),(-7095143070609231,-5439393586742557),(11839963420357033,12378143575827807),(-5439393586742557,0),(1137321035497635,4305441243766194)]),((527,549,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,11997002137923593),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((527,549,3,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,11481719003534310),(-10313627213654658,-5439393586742557),(11839963420357033,12378143575827807),(-5439393586742557,0),(0,4305441243766194)]),((527,549,4,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10925606595211257),(-9365909884197142,-5439393586742557),(11301783264886259,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]),((527,549,5,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10343264502082458),(-8378949989026570,-5439393586742557),(10763603109415485,11301783264886259),(-5439393586742557,0),(0,4305441243766194)]),((527,549,7,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,10754608159951731),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L442S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L442S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L442S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L462S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L462S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L462S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L462S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L462S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L462S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L477S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L477S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L477S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L482S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L482S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L482S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L497S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L497S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L497S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L497S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L497S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L497S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L530S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L530S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L530S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L549S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L549S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L549S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L549S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L549S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L549S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L549S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L549S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L549S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L549S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L549S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L549S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L549S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L549S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L549S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L549S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L549S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L549S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L549S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L549S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L549S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L555S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0004
