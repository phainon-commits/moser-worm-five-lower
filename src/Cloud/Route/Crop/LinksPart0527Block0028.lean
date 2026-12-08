import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0028
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2459,1,0),[(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10686722700608599),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2459,3,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10739651885733219),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2459,4,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11216018154734496,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2459,7,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10191893834862923),(-13598483966856393,-12238635570170754),(11263659753608613,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2459,8,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10161051743462810),(-12238635570170754,-10878787173485114),(11106777401021117,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2467,3,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12996710462631354,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((527,2467,8,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(13290657888294035,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2472,0,0),[(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11605854061935329,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2472,1,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11409060449162105,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2472,2,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11403150285299114,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2474,0,0),[(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2604822216668043,4305441243766194)]),((527,2474,1,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10573819259390272),(-12238635570170754,-11558711371827934),(12255088660761417,12916323731298582),(-5439393586742557,-4079545190056918),(460225367936782,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2459S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2459S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2459S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2459S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2459S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2459S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2459S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2459S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2459S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2459S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2459S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2459S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2459S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2459S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2459S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2467S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2467S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2467S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2467S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2467S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2467S5O0.localLedger at h
  simp at h
theorem linksP527L2467S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2467S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2467S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2467S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2467S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2467S11O0.localLedger at h
  simp at h
theorem linksP527L2467S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2467S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2467S17O0.localLedger at h
  simp at h
theorem linksP527L2467S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2467S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2467S18O0.localLedger at h
  simp at h
theorem linksP527L2472S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2472S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2472S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2472S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2472S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2472S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2472S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2472S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2472S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2474S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2474S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2474S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2474S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2474S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2474S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0028
