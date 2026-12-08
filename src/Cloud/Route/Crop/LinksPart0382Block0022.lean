import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0022
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,10685,5,0),[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8072702332061613),(11558711371827932,12238635570170752),(12916323731298582,13580601794031970),(2039772595028458,2719696793371278),(2152720621883097,3229080932824645)]),((382,10685,7,0),[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(8842797190035550,10611356628042660),(17678029156913308,18357953355256127),(7534522176590839,8072702332061613),(10878787173485113,11558711371827932),(12916323731298582,13629632663319137),(1359848396685639,2039772595028458),(2152720621883097,3229080932824645)]),((382,10685,9,0),[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(8842797190035550,10611356628042660),(17678029156913308,18357953355256127),(8072702332061613,8610882487532388),(10878787173485113,11558711371827932),(12916323731298582,13880426957640324),(2039772595028458,2719696793371278),(2152720621883097,3229080932824645)]),((382,10685,11,0),[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(8842797190035550,10611356628042660),(17678029156913308,18357953355256127),(7534522176590839,8072702332061613),(11558711371827932,12238635570170752),(12916323731298582,13408544832716026),(2039772595028458,2719696793371278),(2152720621883097,3229080932824645)]),((382,10685,12,0),[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(8842797190035550,10611356628042660),(17678029156913308,18357953355256127),(8072702332061613,8610882487532388),(11558711371827932,12238635570170752),(12916323731298582,13939440686005507),(2039772595028458,2719696793371278),(2152720621883097,3229080932824645)]),((382,10696,4,0),[(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14549914784422653),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]),((382,10722,5,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,14657581800282244),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10722,6,0),[(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,13422421684175851),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10722,7,0),[(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,13669185076686556),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10723,5,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,14657581800282244),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10723,6,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14932872073696625),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10723,7,0),[(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,13612991682552018),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10723,8,0),[(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,13853013366564535),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10750,2,0),[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15632033938279713),(0,1359848396685639),(2152720621883097,4305441243766194)]),((382,10750,4,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14933011865429059),(0,1359848396685639),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L10685S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10685S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10685S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L10685S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10685S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10685S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L10685S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10685S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10685S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L10685S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10685S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10685S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L10685S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10685S12O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10685S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L10696S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10696S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10696S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L10696S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10696S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10696S5O0.localLedger at h
  simp at h
theorem linksP382L10722S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10722S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10722S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L10722S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10722S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10722S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L10722S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10722S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10722S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L10723S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10723S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10723S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L10723S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10723S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10723S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L10723S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10723S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10723S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L10723S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10723S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10723S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L10750S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10750S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10750S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L10750S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10750S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10750S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0022
