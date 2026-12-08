import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0508Block0000
import Cloud.Route.Crop.Target0508
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0508Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((508,22,1,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(1228589184106075,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,3,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(711310774937882,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,5,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(711155851110701,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,8,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3531768944644127,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,10,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3531644285006441,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,11,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(1144991566382973,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,12,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(584972915887123,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,14,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(194032365769690,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,16,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,7895370034286155),(16318180760227669,21757574346970226),(940327102612986,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,18,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(193877441942508,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,22,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2988160690614475,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,25,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2987974782021857,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,27,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(3299708904196861,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,28,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(1111373816460518,8483617247246362),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,29,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(21164756520820,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,22,30,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,7786715108812304),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0508.rows batchQueries = true := by native_decide
theorem linksP508L22S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S1O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP508L22S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S3O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP508L22S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S5O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP508L22S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S8O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP508L22S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S10O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP508L22S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S11O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP508L22S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S12O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP508L22S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S14O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP508L22S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S16O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP508L22S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S18O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP508L22S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S22O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP508L22S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S25O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP508L22S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S27O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP508L22S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S28O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP508L22S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S29O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP508L22S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L22S30O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L22S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0508Block0000
