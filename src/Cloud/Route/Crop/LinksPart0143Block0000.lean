import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0143Block0000
import Cloud.Route.Crop.Target0143
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0143Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((143,518,0,0),[(9432317002704587,14148475504056880),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(8610882487532388,13310449947648434),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((143,521,1,0),[(4716158501352293,9432317002704587),(0,7074237752028440),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(6042991949536604,8610882487532388),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-679924198342820,0),(12916323731298582,13992684042240130)]),((143,647,0,0),[(4716158501352293,7074237752028440),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(0,3892962678790824),(-21757574346970227,-16318180760227671),(4394044702547111,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)]),((143,647,1,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,4221577012945152),(-16318180760227671,-10878787173485114),(4443708237509931,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)]),((143,647,2,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(1038843524605701,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)]),((143,647,4,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(3052237185536762,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,16305439536449884),(-8159090380113836,-5439393586742557),(152752011297241,8610882487532388)]),((143,647,5,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(5139247046264792,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15893890514437603),(-8159090380113836,-5439393586742557),(2234235775138503,8610882487532388)]),((143,647,7,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(4217188705468241,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(1315512980369967,8610882487532388)]),((143,647,9,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-25072411022459411,-21757574346970227),(7519123468744934,8610882487532388),(-16318180760227671,-12811574327421587),(12916323731298582,14484234287457082),(-8159090380113836,-5439393586742557),(4659406880654946,8610882487532388)]),((143,647,10,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(4801271710068997,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15299084619268063),(-8159090380113836,-5439393586742557),(8610882487532388,13667379313379966)]),((143,647,11,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(2535137479201784,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,8610882487532388)]),((143,1173,1,0),[(0,4716158501352293),(91965090776369723,99039328528398163),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11465234387746254),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0143.rows batchQueries = true := by native_decide
theorem linksP143L518S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L518S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L518S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP143L518S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L518S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L518S1O0.localLedger at h
  simp at h
theorem linksP143L518S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L518S2O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L518S2O0.localLedger at h
  simp at h
theorem linksP143L521S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L521S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L521S0O0.localLedger at h
  simp at h
theorem linksP143L521S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L521S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L521S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP143L647S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP143L647S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP143L647S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S2O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP143L647S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S4O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP143L647S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S5O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP143L647S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S7O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP143L647S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S9O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP143L647S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S10O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP143L647S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L647S11O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L647S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP143L1173S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1173S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1173S0O0.localLedger at h
  simp at h
theorem linksP143L1173S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1173S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1173S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0143Block0000
