import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0257Block0000
import Cloud.Route.Crop.Target0257
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0257Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((257,682,0,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-5892131450082858,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((257,682,1,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-6467479633134336,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((257,682,2,0),[(56593902016227524,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-6789346494182953,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((257,682,3,0),[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-6836491616234148,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((257,682,4,0),[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-6698909890209711,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((257,936,0,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-6580070344394539,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((257,936,1,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-7642619376286838,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((257,936,3,0),[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8247829667459514,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0257.rows batchQueries = true := by native_decide
theorem linksP257L682S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S0O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP257L682S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S1O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP257L682S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S2O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP257L682S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S3O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP257L682S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S4O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP257L936S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L936S0O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L936S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP257L936S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L936S1O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L936S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP257L936S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L936S3O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L936S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0257Block0000
