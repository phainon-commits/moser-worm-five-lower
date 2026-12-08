import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part1020Block0001
import Cloud.Route.Crop.Target1020
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart1020Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((1020,47,10,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(2411594734223756,8074318583895885),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,12,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(1560524652769611,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,13,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(1439648038770987,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,15,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(1189574320390179,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,16,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(448291909788161,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,17,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8335529524011195),(10878787173485113,16318180760227669),(5439635700258524,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,18,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(3352950098703664,7503845097081073),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,20,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(1439648759346927,8520248445751483),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,21,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(921439366063764,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,22,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(921439366063764,8250069938058153),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target1020.rows batchQueries = true := by native_decide
theorem linksP1020L47S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S10O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP1020L47S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S12O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP1020L47S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S13O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP1020L47S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S14O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S14O0.localLedger at h
  simp at h
theorem linksP1020L47S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S15O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP1020L47S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S16O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP1020L47S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S17O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP1020L47S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S18O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP1020L47S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S20O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP1020L47S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S21O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP1020L47S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S22O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart1020Block0001
