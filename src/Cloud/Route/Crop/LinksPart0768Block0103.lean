import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0103
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0103
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27493,21,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8677977475068924),(-2719696793371279,0),(-2152720621883098,0)]),((768,27493,23,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9766427609138156),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27493,24,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16116471378389179,-13598483966856393),(-10763603109415486,-9537614483878239),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27493,25,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-15822792006976320,-13598483966856393),(-10763603109415486,-9749553161766354),(-2719696793371279,-1359848396685640),(-4305441243766195,-3304852375259288)]),((768,27493,26,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-15673728623917879,-13598483966856393),(-10763603109415486,-9839104177908870),(-1359848396685640,0),(-4305441243766195,-3376901322385931)]),((768,27493,27,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9065332439307030),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27493,28,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9594686260084099),(-5439393586742557,-2719696793371279),(-2152720621883098,-1081212669324062)]),((768,27493,29,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8677977475068924),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27493,30,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8753046355961697),(-2719696793371279,0),(-4305441243766195,-2337190944923954)]),((768,27493,31,0),[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9727177837665696),(-2719696793371279,0),(-2152720621883098,-1165136707948156)]),((768,27494,0,0),[(73100456770960552,75458536021636699),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-8745427526400083,-8610882487532389),(-14406626817526353,-13598483966856393),(-10763603109415486,-10195222175131534),(-4079545190056918,-2719696793371279),(-2152720621883098,-1453996867471759)]),((768,27494,1,0),[(73100456770960552,75458536021636699),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-8879972565267777,-8745427526400083),(-14263671756714508,-13598483966856393),(-10763603109415486,-10394509701234410),(-4079545190056918,-2719696793371279),(-2152720621883098,-1580799498004063)]),((768,27494,2,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9996947778800831),(-2719696793371279,-1359848396685640),(-3703918860256380,-2152720621883098)]),((768,27494,3,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-10047058791422628),(-2719696793371279,-1359848396685640),(-2152720621883098,-1283120209546157)]),((768,27494,4,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9996947778800831),(-1359848396685640,0),(-2152720621883098,-1268393078476686)]),((768,27494,5,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9520390557175353),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27493S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27493S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27493S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27493S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27493S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27493S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27493S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27493S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27493S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27493S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27493S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27493S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27494S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27494S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27494S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27494S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27494S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27494S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0103
