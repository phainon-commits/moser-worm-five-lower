import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part1020Block0000
import Cloud.Route.Crop.Target1020
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart1020Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((1020,24,3,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(822864577419879,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((1020,24,6,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015288213041934,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((1020,24,8,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3015194538169685,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((1020,24,10,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305741092078868,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((1020,24,12,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(305586168251687,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((1020,24,14,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8428117767742410),(10878787173485113,16318180760227669),(4138008218259664,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((1020,24,16,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2479509737180444,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((1020,47,1,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8334352823500556),(0,5439393586742556),(5449476605876283,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,2,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(591296690339892,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,3,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4905396374605684,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,4,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(1455278051493754,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,5,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8234528556176053),(0,5439393586742556),(5449390857339378,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,6,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(915472997277424,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,7,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4905313508372540,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,8,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(1068226449726547,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((1020,47,9,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(143482522400202,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target1020.rows batchQueries = true := by native_decide
theorem linksP1020L24S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L24S3O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L24S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP1020L24S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L24S6O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L24S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP1020L24S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L24S8O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L24S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP1020L24S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L24S10O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L24S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP1020L24S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L24S12O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L24S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP1020L24S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L24S14O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L24S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP1020L24S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L24S16O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L24S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP1020L47S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S1O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP1020L47S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S2O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP1020L47S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S3O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP1020L47S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S4O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP1020L47S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S5O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP1020L47S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S6O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP1020L47S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S7O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP1020L47S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S8O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP1020L47S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1020L47S9O0.localLedger k = some b → Target1020.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1020L47S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart1020Block0000
