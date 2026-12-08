import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0013
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,11006,0,0),[(0,4716158501352293),(153864671106618575,155633230544625685),(0,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(2536166461644646,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,7474860650455257)]),((366,11006,1,0),[(0,4716158501352293),(153864671106618575,155633230544625685),(0,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(842673210020905,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8030529183999036)]),((366,11006,6,0),[(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,14700195940820335)]),((366,11008,4,0),[(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]),((366,11008,5,0),[(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(818407094652693,8610882487532388)]),((366,11008,6,0),[(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(14209645855008630,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,18454511882346841),(10763603109415485,12916323731298582),(-10878787173485114,0),(3436294794271693,8610882487532388)]),((366,11010,1,0),[(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L11004S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11004S10O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11004S10O0.localLedger at h
  simp at h
theorem linksP366L11006S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11006S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11006S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L11006S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11006S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11006S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L11006S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11006S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11006S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L11008S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11008S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11008S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L11008S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11008S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11008S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L11008S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11008S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11008S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L11010S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L11010S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S2O0.localLedger at h
  simp at h
theorem linksP366L11010S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S4O0.localLedger at h
  simp at h
theorem linksP366L11010S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S5O0.localLedger at h
  simp at h
theorem linksP366L11010S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S6O0.localLedger at h
  simp at h
theorem linksP366L11010S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S7O0.localLedger at h
  simp at h
theorem linksP366L11010S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S8O0.localLedger at h
  simp at h
theorem linksP366L11010S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S9O0.localLedger at h
  simp at h
theorem linksP366L11010S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11010S10O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11010S10O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0013
