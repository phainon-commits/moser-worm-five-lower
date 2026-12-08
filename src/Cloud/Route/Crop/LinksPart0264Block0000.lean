import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0264Block0000
import Cloud.Route.Crop.Target0264
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0264Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((264,109,1,0),[(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-2174100110034151,-375550489182813),(-8106647223461002,-5439393586742557),(-3799605580531225,0)]),((264,109,2,0),[(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(0,7074237752028440),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-2045697800914206,-179062400608310),(-8556144656797417,-5439393586742557),(-1620864961441032,0)]),((264,109,4,0),[(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(0,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3130674038374869,0),(-5439393586742557,0),(-4305441243766195,0)]),((264,109,5,0),[(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3774600154248183,0),(-5439393586742557,0),(-4305441243766195,0)]),((264,109,6,0),[(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,5535876543431521),(-21757574346970227,-16318180760227671),(-2004263963766457,0),(-10138493393073296,-5439393586742557),(-8610882487532389,-4305441243766195)]),((264,109,7,0),[(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,5817990671001294),(-21757574346970227,-16318180760227671),(-2726908677670565,0),(-10797435590968174,-5439393586742557),(-8610882487532389,-4305441243766195)]),((264,109,8,0),[(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6209778618424614),(-21757574346970227,-16318180760227671),(-2704334474610363,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((264,109,9,0),[(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2805921991260974,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((264,109,10,0),[(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3130674038374869,0),(-5439393586742557,0),(-4305441243766195,-367478597498684)]),((264,109,11,0),[(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3774600154248183,0),(-5439393586742557,0),(-4305441243766195,0)]),((264,109,13,0),[(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]),((264,295,6,0),[(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,-22097902363611),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((264,295,8,0),[(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,-249125440443268),(-5439393586742557,-2719696793371279),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0264.rows batchQueries = true := by native_decide
theorem linksP264L109S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S0O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S0O0.localLedger at h
  simp at h
theorem linksP264L109S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S1O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP264L109S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S2O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP264L109S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S3O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S3O0.localLedger at h
  simp at h
theorem linksP264L109S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S4O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP264L109S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S5O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP264L109S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S6O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP264L109S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S7O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP264L109S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S8O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP264L109S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S9O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP264L109S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S10O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP264L109S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S11O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP264L109S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S12O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S12O0.localLedger at h
  simp at h
theorem linksP264L109S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L109S13O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L109S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP264L295S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L295S6O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L295S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP264L295S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P264L295S8O0.localLedger k = some b → Target0264.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P264L295S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0264Block0000
