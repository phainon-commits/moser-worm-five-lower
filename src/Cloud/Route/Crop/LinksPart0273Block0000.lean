import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0273Block0000
import Cloud.Route.Crop.Target0273
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0273Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((273,80,0,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-16318180760227671,-10878787173485114),(-6533038352765983,-4305441243766195),(0,2719696793371278),(-4069326522502414,0)]),((273,80,1,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-7081522023608241,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]),((273,80,2,0),[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-7221052186975464,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]),((273,88,1,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8314299195079801,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]),((273,88,6,0),[(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]),((273,88,7,0),[(56593902016227524,58951981266903670),(219301370312881648,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8299172144363418,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0273.rows batchQueries = true := by native_decide
theorem linksP273L80S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L80S0O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L80S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP273L80S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L80S1O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L80S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP273L80S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L80S2O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L80S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP273L88S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L88S1O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L88S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP273L88S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L88S6O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L88S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP273L88S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L88S7O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L88S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0273Block0000
