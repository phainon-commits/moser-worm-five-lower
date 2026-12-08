import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0017
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2179,2,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12775037524364656),(-16998104958570491,-16318180760227671),(15069044353181679,17205944009717810),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2179,3,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12133458324329157),(-16998104958570491,-16318180760227671),(13339385395110303,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4175096261910987)]),((527,2179,4,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(9002635126734629,10763603109415485),(-16998104958570491,-16318180760227671),(15069044353181679,16391201043721945),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2179,5,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12775031759757133),(-16998104958570491,-16318180760227671),(15069044353181679,17205934642230585),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2179,7,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12133459765481038),(-16998104958570491,-16318180760227671),(13339374586471197,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2179,8,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(9002629362127106,10763603109415485),(-16998104958570491,-16318180760227671),(15069044353181679,16391209690633230),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2179,9,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12775037524364656),(-16998104958570491,-16318180760227671),(15069044353181679,17205944009717810),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2179,10,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11936447097621939),(-16998104958570491,-16318180760227671),(13780405973084097,15069044353181679),(-2719696793371279,-765263177897840),(4305441243766194,5382336222055505)]),((527,2179,11,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(9322536977193831,10763603109415485),(-16998104958570491,-16318180760227671),(15069044353181679,16109947283824985),(-2719696793371279,0),(4305441243766194,6010040732359001)]),((527,2179,12,0),[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12775013745358624),(-16998104958570491,-16318180760227671),(15069044353181679,16972388774194257),(-2719696793371279,0),(4305441243766194,6164179131765532)]),((527,2186,4,0),[(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12243160246644379),(-16998104958570491,-16318180760227671),(13205022481811540,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4271020772246157)]),((527,2186,5,0),[(7074237752028440,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12200822086691455),(-16998104958570491,-16318180760227671),(13191650033509982,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4259522541965525)]),((527,2200,0,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-19377839652770359,-19037877553598949),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(12916323731298582,14577472490686518),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2200,1,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,14589841897279069),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((527,2200,2,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,14589841897279069),(-2719696793371279,0),(0,3915544808186370)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2179S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2179S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2179S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2179S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2179S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S6O0.localLedger at h
  simp at h
theorem linksP527L2179S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2179S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2179S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2179S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2179S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2179S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2179S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2179S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2186S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2186S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2186S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2186S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2186S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2186S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2200S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2200S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2200S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2200S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2200S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2200S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2200S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2200S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2200S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0017
