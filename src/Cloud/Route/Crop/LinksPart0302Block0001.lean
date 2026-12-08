import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0001
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,369,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(251905422421251,2152720621883097)]),((302,369,3,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(169982423183591,2152720621883097)]),((302,386,0,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8072702332061613,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-1359848396685640,0),(466933929941713,2152720621883097)]),((302,386,1,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8072702332061613,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(423625154197097,2152720621883097)]),((302,386,5,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(45507252938713,2152720621883097)]),((302,389,0,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4283715879163759)]),((302,389,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(28436088335187,2152720621883097)]),((302,389,5,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(58914288885409,2152720621883097)]),((302,390,2,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(56431904770803,2152720621883097)]),((302,424,0,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(273335350888131,2152720621883097)]),((302,425,3,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(155714298988141,2152720621883097)]),((302,425,6,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(94134599699268,2152720621883097)]),((302,426,0,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-679924198342820,0),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-1359848396685640,0),(596044565211051,2152720621883097)]),((302,432,4,0),[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8252537190078012),(1359848396685639,2719696793371278),(9687242798473936,10739513535152666),(-5439393586742557,-2719696793371279),(1494739672292684,2152720621883097)]),((302,440,3,0),[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(533468309396634,4305441243766194)]),((302,440,4,0),[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(378893240970232,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L369S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L369S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L369S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L369S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L369S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L369S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L386S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L386S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L386S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L386S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L386S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L386S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L386S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L386S5O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L386S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP302L389S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L389S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L389S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP302L389S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L389S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L389S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP302L389S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L389S5O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L389S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP302L390S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L390S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L390S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP302L424S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L424S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L424S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP302L425S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L425S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L425S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP302L425S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L425S6O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L425S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP302L426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L426S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L426S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP302L432S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L432S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L432S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP302L440S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L440S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L440S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP302L440S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L440S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L440S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0001
