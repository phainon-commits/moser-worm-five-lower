import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0011
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,9736,0,0),[(14737995316725916,15327515129394953),(155633230544625685,159170349420639905),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(0,2719696793371278),(7124464026199203,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]),((366,9736,1,0),[(14737995316725916,15327515129394953),(155633230544625685,159170349420639905),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(0,2719696793371278),(7071273272008226,8610882487532388),(-2719696793371279,0),(4716890105722,2152720621883097)]),((366,9736,2,0),[(14148475504056880,14737995316725916),(155633230544625685,159170349420639905),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(0,2719696793371278),(7204758523811606,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]),((366,9736,3,0),[(14148475504056880,15327515129394953),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,2719696793371278),(6545127455317726,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]),((366,9736,4,0),[(14148475504056880,15327515129394953),(162707468296654125,169781706048682566),(0,7074237752028440),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,2719696793371278),(7218448746102872,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]),((366,9736,5,0),[(14148475504056880,15327515129394953),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,2719696793371278),(7218448746102872,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]),((366,9740,0,0),[(15327515129394953,16506554754733027),(155633230544625685,162707468296654125),(0,7074237752028440),(8839014578456653,9178976677628063),(4036351166030806,4305441243766194),(0,2719696793371278),(6814846235561094,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]),((366,9740,2,0),[(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(7280837652172791,8610882487532388),(-5439393586742557,-2719696793371279),(0,2192089288385720)]),((366,9740,3,0),[(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(6940286256990140,8610882487532388),(-2719696793371279,0),(0,3775677415279050)]),((366,9740,4,0),[(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(6940286256990140,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((366,9743,1,0),[(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,3657813529287152)]),((366,9743,4,0),[(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(6033202204810611,8610882487532388),(-10878787173485114,-5439393586742557),(543526828948388,4305441243766194)]),((366,9804,0,0),[(16506554754733027,17685594380071100),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,4843621399236968),(0,4981454606264598),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]),((366,9830,0,0),[(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8529936589269883)]),((366,9897,0,0),[(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6456755301413671),(2719696793371278,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((366,9897,1,0),[(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5899511588864223),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,4138866424204657)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L9736S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9736S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9736S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L9736S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9736S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9736S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L9736S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9736S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9736S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L9736S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9736S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9736S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L9736S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9736S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9736S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L9736S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9736S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9736S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L9740S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9740S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9740S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L9740S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9740S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9740S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L9740S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9740S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9740S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L9740S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9740S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9740S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L9743S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9743S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9743S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L9743S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9743S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9743S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L9804S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9804S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9804S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L9830S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9830S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9830S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L9897S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9897S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9897S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L9897S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9897S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9897S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0011
