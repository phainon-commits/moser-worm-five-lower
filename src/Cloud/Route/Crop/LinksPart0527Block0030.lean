import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0030
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2491,9,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11528801435478693),(-14975611594448341,-13598483966856393),(14441066024020839,15069044353181679),(-5439393586742557,-2719696793371279),(1093646207175307,2152720621883097)]),((527,2491,10,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12376717556041798),(-16135088898960759,-13598483966856393),(13017657605218180,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2491,12,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12518047718108088),(-16311407346388105,-13598483966856393),(15069044353181679,16532786289671129),(-2719696793371279,0),(2152720621883097,3735383529268981)]),((527,2491,17,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12455261774695020),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2491,18,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16748570681353049),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2491,19,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12376721879497440),(-16135100428175805,-13598483966856393),(13017641752547491,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2491,21,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12325612148622279),(-15927875037513711,-13598483966856393),(13179568136717642,15069044353181679),(-2719696793371279,0),(4305441243766194,5875421294025463)]),((527,2491,22,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17083572200642899),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2491,28,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11169702415590679),(-14044260706324659,-13598483966856393),(15174825621805298,15478742936179067),(-5439393586742557,-4835432053674557),(4305441243766194,4651507206620569)]),((527,2492,3,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10272439813478519),(-16318180760227671,-14958332363542032),(13062187757181738,15069044353181679),(-5439393586742557,-2719696793371279),(753042930524948,2152720621883097)]),((527,2493,0,0),[(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9207713201094393,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16156151333698045),(-4079545190056918,-2719696793371279),(3019078442488329,4305441243766194)]),((527,2493,1,0),[(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9266911396900313,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15740525293015098),(-5439393586742557,-4079545190056918),(3095229628443552,4305441243766194)]),((527,2493,4,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8627958696167496,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16149607063007521),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((527,2493,6,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16833520820116243),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2491S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2491S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2491S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2491S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2491S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2491S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S19O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2491S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S21O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2491S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S22O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2491S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S27O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S27O0.localLedger at h
  simp at h
theorem linksP527L2491S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2491S28O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2491S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2492S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2492S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2492S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2493S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2493S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2493S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2493S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2493S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2493S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2493S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2493S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2493S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2493S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2493S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2493S5O0.localLedger at h
  simp at h
theorem linksP527L2493S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2493S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2493S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0030
