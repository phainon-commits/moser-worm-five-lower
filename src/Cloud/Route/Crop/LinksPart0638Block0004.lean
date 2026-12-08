import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0638Block0004
import Cloud.Route.Crop.Target0638
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0638Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((638,3329,1,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,11668103896848755),(16318180760227669,21757574346970226),(12374748221996741,17221764975064777),(0,2719696793371278),(0,2152720621883097)]),((638,3329,2,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(9076839316498947,17221764975064777),(0,2719696793371278),(0,2152720621883097)]),((638,3330,4,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,16833858049656340),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,5,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,14123531265525784),(0,5439393586742556),(8610882487532388,16576412839405452),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,6,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17027730447567266),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,7,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,16833858049656340),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,8,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,14549418307599732),(0,5439393586742556),(8610882487532388,16833858049656340),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,10,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,14549418307599732),(5439393586742556,10878787173485113),(8610882487532388,16988283958863083),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,12,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8368746633710799),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,26,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(451539545551450,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,29,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(244830087262667,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3330,36,0),[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,16685066323727423),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3471,1,0),[(9432317002704587,14148475504056880),(261746796825052290,263515356263059400),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5650891632443129,5919981710178516),(5439393586742556,7710203634886891),(8610882487532388,9149062643003162),(0,2719696793371278),(562132820304921,2152720621883097)]),((638,3482,0,0),[(15327515129394953,16506554754733027),(261746796825052290,263515356263059400),(3537118876014220,7074237752028440),(14059230671486038,14958332363542030),(6189071787913903,6458161865649291),(5439393586742556,6356178032231472),(8610882487532388,8879972565267775),(322190399645846,2350177164521470),(1492972099510934,2152720621883097)]),((638,3491,0,0),[(9432317002704587,11790396253380733),(261746796825052290,263515356263059400),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(5919981710178516,6458161865649291),(6799241983428195,8159090380113834),(8610882487532388,9657740978322929),(1359848396685639,2719696793371278),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0638.rows batchQueries = true := by native_decide
theorem linksP638L3329S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3329S1O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3329S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP638L3329S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3329S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3329S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP638L3330S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S4O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP638L3330S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S5O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP638L3330S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S6O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP638L3330S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S7O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP638L3330S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S8O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP638L3330S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S10O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP638L3330S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S12O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP638L3330S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S14O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S14O0.localLedger at h
  simp at h
theorem linksP638L3330S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S26O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP638L3330S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S29O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP638L3330S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3330S36O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3330S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP638L3471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3471S1O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP638L3482S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3482S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3482S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP638L3491S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3491S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3491S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0638Block0004
