import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0781Block0002
import Cloud.Route.Crop.Target0781
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0781Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((781,205,0,0),[(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(4305441243766194,6567141050296314),(-8159090380113836,-5439393586742557),(-6138233353880296,-4305441243766195)]),((781,205,1,0),[(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19182917600894280),(1614540466412322,2152720621883097),(-21757574346970227,-19037877553598949),(4510511391790614,7042756479167717),(-8159090380113836,-5439393586742557),(-5197924265665818,-4305441243766195)]),((781,205,2,0),[(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19311071311314795),(1076360310941548,1614540466412322),(-21757574346970227,-19037877553598949),(4305441243766194,6650313528214592),(-8159090380113836,-5439393586742557),(-5292195054217818,-4305441243766195)]),((781,205,3,0),[(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19543080190870294),(538180155470774,1076360310941548),(-21726055634762097,-19037877553598949),(4305441243766194,6243803493753383),(-8159090380113836,-5439393586742557),(-5358936959543568,-4305441243766195)]),((781,205,4,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-19037877553598949,-16318180760227671),(768229068468441,2152720621883097),(-21086042246245042,-16318180760227671),(4305441243766194,7160836537941729),(-8159090380113836,-5439393586742557),(-5858757254828252,-4305441243766195)]),((781,250,3,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,7996444500867216),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((781,697,1,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(5477236793979395,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]),((781,822,0,0),[(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0781.rows batchQueries = true := by native_decide
theorem linksP781L139S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S8O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S8O0.localLedger at h
  simp at h
theorem linksP781L139S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S9O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S9O0.localLedger at h
  simp at h
theorem linksP781L205S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L205S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L205S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP781L205S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L205S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L205S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP781L205S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L205S2O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L205S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP781L205S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L205S3O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L205S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP781L205S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L205S4O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L205S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP781L250S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L250S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L250S0O0.localLedger at h
  simp at h
theorem linksP781L250S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L250S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L250S1O0.localLedger at h
  simp at h
theorem linksP781L250S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L250S2O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L250S2O0.localLedger at h
  simp at h
theorem linksP781L250S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L250S3O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L250S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP781L329S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L329S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L329S0O0.localLedger at h
  simp at h
theorem linksP781L329S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L329S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L329S1O0.localLedger at h
  simp at h
theorem linksP781L697S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L697S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L697S0O0.localLedger at h
  simp at h
theorem linksP781L697S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L697S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L697S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP781L822S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0781Block0002
