import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0012
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,829,2,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12704880809657449),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,829,5,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15815460146782960),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,829,6,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17010922293181979),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,829,7,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(555522256627882,4305441243766194),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,829,8,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(555523697779763,4305441243766194),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,829,11,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4554834017883343,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17086912070126557),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,829,12,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4552603114771929,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17156736599325249),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,966,0,0),[(0,4716158501352293),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(12916323731298582,15012005002893137),(-7479166181771017,-6799241983428197),(0,2152720621883097)]),((527,966,1,0),[(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8095863804513226),(-17678029156913310,-16318180760227671),(11563322787630382,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((527,971,1,0),[(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]),((527,971,2,0),[(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14398696879302479),(-7479166181771017,-6799241983428197),(1076360310941548,1614540466412322)]),((527,971,3,0),[(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14398641394955070),(-7479166181771017,-6799241983428197),(1076360310941548,1614540466412322)]),((527,976,0,0),[(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]),((527,1211,0,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10644700152917561),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((527,1211,1,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10074354928620136),(-19037877553598949,-16318180760227671),(11810044386736545,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L829S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S1O0.localLedger at h
  simp at h
theorem linksP527L829S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L829S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L829S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L829S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L829S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L829S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L829S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L966S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L966S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L966S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L966S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L966S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L966S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L971S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L971S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L971S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L971S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L971S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L971S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L971S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L971S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L971S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L976S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L976S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L976S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L1211S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L1211S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1211S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1211S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0012
