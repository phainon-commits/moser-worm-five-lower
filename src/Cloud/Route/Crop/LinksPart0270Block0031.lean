import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0031
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8496,1,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2535048127785177,4305441243766194)]),((270,8496,11,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4272799874242954)]),((270,8496,13,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4035700846244615)]),((270,8496,19,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9550048021729484),(-13295191752110902,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,-165361369677938),(4305441243766194,5779854909932661)]),((270,8498,0,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4030181234541310)]),((270,8498,1,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9654061717571352),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,8498,2,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9616877116744020),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,-156368581942005),(4305441243766194,5759926661725532)]),((270,8499,0,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(3389431417413187,4305441243766194)]),((270,8499,6,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4139208697776337)]),((270,8507,0,0),[(0,589519812669036),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(717966014323225,2152720621883097)]),((270,8507,5,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,0),(27743614856483,2152720621883097)]),((270,8508,0,0),[(0,589519812669036),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9222714871597150),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1214137313045828,2152720621883097)]),((270,8508,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-11348596922004880),(8610882487532388,8933284736504707),(-13301378617134999,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(1522120116875216,2152720621883097)]),((270,8508,5,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9569536718612982),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,0),(751126919099480,2152720621883097)]),((270,8508,8,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9642564207866661),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(45430871889032,2152720621883097)]),((270,8508,15,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,6065781604802980)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8496S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8496S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8496S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8496S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8496S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8496S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8496S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8496S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8496S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8496S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8496S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8496S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8498S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8498S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8498S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8498S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8498S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8498S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8498S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8498S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8498S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8499S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8499S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8499S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8499S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8499S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8499S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8507S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8507S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8507S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8507S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8507S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8508S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8508S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8508S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8508S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8508S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8508S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8508S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8508S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8508S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8508S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8508S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8508S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8508S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8508S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8508S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0031
