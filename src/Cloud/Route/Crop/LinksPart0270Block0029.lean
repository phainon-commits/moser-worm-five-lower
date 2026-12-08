import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0029
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8476,3,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10892756979241246),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(765364058529493,2152720621883097)]),((270,8476,6,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-11142568407979756),(10225422953944710,10763603109415485),(-16205896293742129,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,8476,7,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(326932509909482,2152720621883097)]),((270,8476,13,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6343648657780157)]),((270,8477,11,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6108361157695932)]),((270,8477,12,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13347197158879956,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6069023475958746)]),((270,8483,0,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-13685021174128270),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(783013845613143,2152720621883097)]),((270,8483,2,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-11062178073767282),(8610882487532388,9448317110466737),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,8483,5,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(38599091398296,2152720621883097)]),((270,8483,10,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-11160931565244381),(8610882487532388,9415710328588635),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,8483,11,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-11062201852773314),(8610882487532388,9448309184131393),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,8483,18,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-11062178073767282),(8610882487532388,9448317110466737),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,8486,0,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(3011403588147349,4305441243766194)]),((270,8486,1,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2580882522200822,4305441243766194)]),((270,8486,3,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-11050146617290769),(8610882487532388,9435826647116203),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(3016129845740297,4305441243766194)]),((270,8486,4,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9625601850230132),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8476S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8476S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8476S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8476S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8476S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8476S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8476S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8476S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8476S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8476S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8476S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8476S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8477S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8477S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8477S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8477S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8477S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8477S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8483S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8483S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8483S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8483S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8483S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8483S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8483S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8483S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8483S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8483S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8483S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8483S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8483S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8483S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8483S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8483S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8483S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8483S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8486S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8486S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8486S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8486S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0029
