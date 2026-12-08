import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0034
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8556,1,0),[(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12338576750941582),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10629058070547791),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]),((270,8556,3,0),[(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-11643336260626038),(9687242798473936,9910604766744885),(-12998808779769740,-12238635570170754),(10322738896420753,10763603109415485),(-4079545190056918,-2719696793371279),(3624770798965119,4305441243766194)]),((270,8556,6,0),[(0,2358079250676146),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10918888665719100),(9687242798473936,10180369663848438),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,8556,7,0),[(0,2358079250676146),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(752954299684281,2152720621883097)]),((270,8556,8,0),[(0,2358079250676146),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(701696130165401,2152720621883097)]),((270,8556,10,0),[(0,2358079250676146),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3841321883447603)]),((270,8556,11,0),[(0,2358079250676146),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10918903077237908),(9687242798473936,10180363899240915),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4239828480939019)]),((270,8557,0,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12333797170729046),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10629058070547791,10763603109415485),(-5439393586742557,-4079545190056918),(3339942982403878,4305441243766194)]),((270,8557,1,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(3022272035056090,4305441243766194)]),((270,8557,2,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-12238635570170754,-11521147477839983),(9687242798473936,9953146849688938),(-13130198596738497,-12238635570170754),(10245317335082642,10763603109415485),(-4079545190056918,-2719696793371279),(3577599015604130,4305441243766194)]),((270,8557,7,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(581749779705807,2152720621883097)]),((270,8557,9,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3903394456679695)]),((270,8557,11,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3466586365653359)]),((270,8560,5,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(927648568942013,2152720621883097)]),((270,8560,6,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(941637830248536,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8556S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8556S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S2O0.localLedger at h
  simp at h
theorem linksP270L8556S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8556S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8556S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8556S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8556S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8556S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8556S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8556S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8557S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8557S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8557S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8557S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8557S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8557S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8557S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8557S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8557S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8557S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8557S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8557S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8557S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8557S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8557S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8557S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8557S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8557S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8560S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8560S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0034
