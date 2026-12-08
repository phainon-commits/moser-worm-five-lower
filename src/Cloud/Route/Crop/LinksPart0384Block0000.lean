import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0384Block0000
import Cloud.Route.Crop.Target0384
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0384Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((384,664,1,0),[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8515013461544628,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-2497173215206961),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((384,664,2,0),[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-465707509691187),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((384,664,3,0),[(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-15881250171291469,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((384,664,4,0),[(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-14229839275161820,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((384,664,5,0),[(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-11283920187324258,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((384,664,8,0),[(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-14458547196334441,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((384,664,9,0),[(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-14546434402630621,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((384,964,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12298357804829313,-9219973800719947),(-5439393586742557,-2719696793371279),(-1555123936096469,0)]),((384,964,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12763800142574441,-9426277574754296),(-5439393586742557,-2719696793371279),(-1727653595229301,0)]),((384,988,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-10582275938626563,-8610882487532389),(-5439393586742557,-2719696793371279),(-1587933920389759,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0384.rows batchQueries = true := by native_decide
theorem linksP384L62S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L62S0O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L62S0O0.localLedger at h
  simp at h
theorem linksP384L62S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L62S1O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L62S1O0.localLedger at h
  simp at h
theorem linksP384L664S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S1O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP384L664S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S2O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP384L664S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S3O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP384L664S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S4O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP384L664S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S5O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP384L664S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S6O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S6O0.localLedger at h
  simp at h
theorem linksP384L664S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S7O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S7O0.localLedger at h
  simp at h
theorem linksP384L664S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S8O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP384L664S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S9O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP384L664S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S10O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S10O0.localLedger at h
  simp at h
theorem linksP384L664S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L664S11O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L664S11O0.localLedger at h
  simp at h
theorem linksP384L964S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L964S0O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L964S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP384L964S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L964S1O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L964S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP384L988S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S0O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0384Block0000
