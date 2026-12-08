import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0115Block0000
import Cloud.Route.Crop.Target0115
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0115Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((115,62,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-11660552260993580,-8610882487532389),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(0,5439393586742556),(0,4074604020689752)]),((115,62,1,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12142353834313139,-8610882487532389),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(0,5439393586742556),(0,4305441243766194)]),((115,62,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-11173558938023589,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(0,4305441243766194)]),((115,62,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16566189307963350,21757574346970226),(-11152069201753657,-8610882487532389),(16318180760227669,21403631047935627),(-12916323731298583,-10763603109415486),(0,5439393586742556),(0,2985994639337696)]),((115,79,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-756175994713717),(16318180760227669,21757574346970226),(-9439659390543080,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)]),((115,79,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-7207289907090160,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4109229856352798)]),((115,79,7,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-7712103793641671,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4280845825193229)]),((115,79,8,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-7199720256836475,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(0,3904494055564714)]),((115,96,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-1822632709930693),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]),((115,111,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,-833546395160062),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,4305441243766194)]),((115,111,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,-34386604450839),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]),((115,111,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,-833546395160062),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,4305441243766194)]),((115,354,0,0),[(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-11622854610096698,-8610882487532389),(0,5439393586742556),(0,538180155470774)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0115.rows batchQueries = true := by native_decide
theorem linksP115L62S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L62S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L62S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP115L62S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L62S1O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L62S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP115L62S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L62S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L62S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP115L62S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L62S3O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L62S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP115L79S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L79S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L79S0O0.localLedger at h
  simp at h
theorem linksP115L79S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L79S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L79S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP115L79S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L79S3O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L79S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP115L79S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L79S4O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L79S4O0.localLedger at h
  simp at h
theorem linksP115L79S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L79S7O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L79S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP115L79S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L79S8O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L79S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP115L96S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L96S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L96S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP115L111S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L111S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L111S0O0.localLedger at h
  simp at h
theorem linksP115L111S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L111S1O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L111S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP115L111S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L111S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L111S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP115L111S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L111S3O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L111S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP115L354S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L354S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L354S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0115Block0000
