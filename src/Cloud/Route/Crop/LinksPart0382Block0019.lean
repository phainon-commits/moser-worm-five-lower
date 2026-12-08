import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0019
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,10127,2,0),[(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6262336706939937,8610882487532388),(2719696793371278,5439393586742556),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)]),((382,10127,4,0),[(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(5749749247143614,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)]),((382,10132,1,0),[(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,7837889691522100),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10132,2,0),[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,6794745049128274),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10132,3,0),[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,6794745049128274),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10132,4,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5909926793506465),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10132,5,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5909926793506465),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10134,1,0),[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,6856248367367467),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10134,2,0),[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,6856248367367467),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10134,3,0),[(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,7899393730337233),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10134,4,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,5971430832321598),(0,2719696793371278),(4544420974968922,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10134,5,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,5971430832321598),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10134,10,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,16606989038283566),(1359848396685639,2719696793371278),(0,2152720621883097)]),((382,10355,5,0),[(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(10763603109415485,12695264003157147),(0,1359848396685639),(2152720621883097,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L10105S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10105S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10105S9O0.localLedger at h
  simp at h
theorem linksP382L10127S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10127S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10127S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L10127S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10127S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10127S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L10132S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10132S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10132S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L10132S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10132S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10132S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L10132S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10132S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10132S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L10132S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10132S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10132S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L10132S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10132S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10132S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L10134S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10134S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10134S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L10134S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10134S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10134S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L10134S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10134S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10134S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L10134S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10134S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10134S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L10134S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10134S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10134S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L10134S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10134S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10134S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L10134S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10134S12O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10134S12O0.localLedger at h
  simp at h
theorem linksP382L10355S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10355S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10355S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0019
