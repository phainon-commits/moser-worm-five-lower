import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0258Block0000
import Cloud.Route.Crop.Target0258
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0258Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((258,213,0,0),[(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-2175906593916682,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,213,1,0),[(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-2485184993286872,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,213,2,0),[(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-2785253711563075,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,213,3,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-5162332858242664),(-21757574346970227,-16318180760227671),(-6104047790116822,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,227,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-2531916504748290,0),(-8159090380113836,-5439393586742557),(0,3217632422283900)]),((258,227,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(-2835289784287072,0),(-8159090380113836,-5439393586742557),(0,3463713429379066)]),((258,227,2,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(-3137105178642754,0),(-8159090380113836,-5439393586742557),(0,3655835548330811)]),((258,227,3,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-2403359271801163,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,227,4,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(-2703549046835349,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,227,5,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(-3000871650202767,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,227,6,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(-3282051190777867,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,247,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-2227411200407171,0),(-8159090380113836,-5439393586742557),(0,2973540204784181)]),((258,247,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-2103157246975990,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,247,2,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-3375012692846198,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0258.rows batchQueries = true := by native_decide
theorem linksP258L213S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L213S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L213S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP258L213S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L213S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L213S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP258L213S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L213S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L213S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP258L213S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L213S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L213S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP258L220S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L220S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L220S0O0.localLedger at h
  simp at h
theorem linksP258L227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L227S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP258L227S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L227S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L227S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP258L227S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L227S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L227S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP258L227S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L227S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L227S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP258L227S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L227S4O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L227S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP258L227S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L227S5O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L227S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP258L227S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L227S6O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L227S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP258L233S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L233S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L233S0O0.localLedger at h
  simp at h
theorem linksP258L247S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L247S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L247S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP258L247S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L247S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L247S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP258L247S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L247S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L247S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0258Block0000
