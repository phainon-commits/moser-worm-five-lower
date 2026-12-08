import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0765Block0000
import Cloud.Route.Crop.Target0765
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0765Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((765,35,1,0),[(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624777846760907,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,3,0),[(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(2624717318381915,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,6,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3103710807261816,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,8,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3103692072287366,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,9,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(2164813327314542,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,10,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(1614837343699759,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,12,0),[(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(3495681780973992,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,14,0),[(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2106812008145592,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,16,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(3772919050579278,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,17,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(459015520932885,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,19,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(2563347306691692,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,21,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(3663991747399963,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,22,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(2400531731811113,7809627261988543),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,23,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(1013947625865597,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,35,24,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(495760570436586,7446121920225110),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,51,0,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(751724276554054,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0765.rows batchQueries = true := by native_decide
theorem linksP765L35S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S1O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP765L35S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S3O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP765L35S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S6O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP765L35S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S8O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP765L35S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S9O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP765L35S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S10O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP765L35S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S12O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP765L35S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S14O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP765L35S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S16O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP765L35S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S17O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP765L35S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S19O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP765L35S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S21O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP765L35S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S22O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP765L35S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S23O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP765L35S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L35S24O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L35S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP765L51S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S0O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0765Block0000
