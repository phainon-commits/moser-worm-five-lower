import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0010
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,9684,2,0),[(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,3767261088295419),(0,2719696793371278),(4843743897146832,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((366,9686,0,0),[(11790396253380733,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(6119317785085375,6799241983428195),(4036351166030806,4305441243766194),(0,339962099171409),(4913773069912593,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]),((366,9686,1,0),[(11790396253380733,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(6119317785085375,6799241983428195),(4036351166030806,4305441243766194),(0,339962099171409),(4913773069912593,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((366,9699,2,0),[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(0,5439393586742556),(4512379845204017,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((366,9729,0,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4176735572175349,8610882487532388),(-5439393586742557,0),(0,7909697966284656)]),((366,9729,1,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4380968410957048,8610882487532388),(-5439393586742557,0),(0,7909697966284656)]),((366,9729,2,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((366,9729,3,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),((366,9729,4,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(3988346036594769,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),((366,9729,5,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(3988365492145159,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),((366,9729,6,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14025597789468836),(-5439393586742557,0),(0,8610882487532388)]),((366,9729,7,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14025579054494386),(-5439393586742557,0),(0,8610882487532388)]),((366,9729,8,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14613865178555374),(-5439393586742557,0),(0,8610882487532388)]),((366,9729,9,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((366,9729,10,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]),((366,9731,0,0),[(14148475504056880,15327515129394953),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4610850870912488,8610882487532388),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L9684S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9684S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9684S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L9686S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9686S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9686S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L9686S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9686S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9686S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L9699S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9699S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9699S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L9729S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L9729S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L9729S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L9729S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L9729S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L9729S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L9729S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L9729S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L9729S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L9729S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L9729S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9729S10O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9729S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L9731S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9731S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9731S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0010
