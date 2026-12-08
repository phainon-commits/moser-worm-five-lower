import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0056
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0056
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4961,1,0),[(9432317002704587,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15288634106404742),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,2,0),[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,16006489152033150),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,3,0),[(9432317002704587,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10757891824512040),(-16318180760227671,-13598483966856393),(9669773875951322,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,4,0),[(9432317002704587,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10646933938332736),(-13598483966856393,-10878787173485114),(9770039135751337,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,5,0),[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(9053953104056561,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,6,0),[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(9150890023587964,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,7,0),[(9432317002704587,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15488697692795407),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,8,0),[(9432317002704587,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16006280185010440),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,9,0),[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16614929785146546),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4961,10,0),[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15419768839490606),(-4079545190056918,-2719696793371279),(105464935785792,2152720621883097)]),((527,4961,11,0),[(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9337310225123487,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4973,1,0),[(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10130402766414716,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((527,4991,0,0),[(11790396253380733,14148475504056880),(314803579965265592,318340698841279812),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12993281241731089,15069044353181679),(-5439393586742557,-4079545190056918),(947527097409256,2152720621883097)]),((527,4991,1,0),[(11790396253380733,14148475504056880),(311266461089251372,314803579965265592),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12949122906952766,15069044353181679),(-5439393586742557,-4079545190056918),(653832593901648,2152720621883097)]),((527,4991,2,0),[(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12676534793314809),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(349692621562302,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4961S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4961S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4961S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4961S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4961S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4961S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4961S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4961S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4961S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4961S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4961S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4961S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4961S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4973S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4973S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4973S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4991S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4991S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4991S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4991S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4991S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4991S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4991S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4991S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4991S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L5013S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5013S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5013S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0056
