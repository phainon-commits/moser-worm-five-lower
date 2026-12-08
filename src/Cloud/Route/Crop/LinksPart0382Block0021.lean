import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0021
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,10612,11,0),[(11790396253380733,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,13282077269996000),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,10626,3,0),[(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14694504832043219),(0,1359848396685639),(3229080932824645,4305441243766194)]),((382,10626,4,0),[(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14233586990627732),(0,1359848396685639),(3229080932824645,4305441243766194)]),((382,10627,3,0),[(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8582756967427505),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10627,5,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7740603292659612),(5439393586742556,8159090380113834),(9050586573263109,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10627,7,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7740603292659612),(8159090380113834,10878787173485113),(9058057504612961,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10627,9,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,13905707643932591),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10637,0,0),[(9432317002704587,10021836815373623),(155633230544625685,159170349420639905),(9727076909039105,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(12916323731298582,13892346724846078),(1359848396685639,2719696793371278),(3229080932824645,3498171010560032)]),((382,10653,0,0),[(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,13815830206889084),(0,1359848396685639),(3229080932824645,3767261088295419)]),((382,10653,1,0),[(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14365198024410186),(0,1359848396685639),(3229080932824645,3767261088295419)]),((382,10663,0,0),[(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,13944366543133939),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419)]),((382,10663,1,0),[(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14366621161892436),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419)]),((382,10685,2,0),[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8072702332061613),(10878787173485113,11558711371827932),(12916323731298582,13529213200267881),(2039772595028458,2719696793371278),(2152720621883097,3229080932824645)]),((382,10685,4,0),[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8072702332061613),(11558711371827932,12238635570170752),(12916323731298582,13626232265456488),(1359848396685639,2039772595028458),(2152720621883097,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L10612S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10612S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10612S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L10626S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10626S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10626S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L10626S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10626S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10626S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L10627S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10627S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10627S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L10627S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10627S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10627S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L10627S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10627S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10627S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L10627S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10627S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10627S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L10637S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10637S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10637S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L10653S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10653S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10653S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L10653S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10653S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10653S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L10653S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10653S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10653S2O0.localLedger at h
  simp at h
theorem linksP382L10663S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10663S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10663S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L10663S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10663S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10663S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L10663S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10663S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10663S2O0.localLedger at h
  simp at h
theorem linksP382L10685S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10685S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10685S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L10685S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10685S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10685S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0021
