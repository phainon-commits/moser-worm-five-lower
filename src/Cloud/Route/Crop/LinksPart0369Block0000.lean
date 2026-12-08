import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0000
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,126,0,0),[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10673389883983762,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((369,132,10,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8813308121855616),(0,2719696793371278),(-2152720621883098,0)]),((369,132,13,0),[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9212160595798414),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((369,171,0,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(7479166181771014,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8536542108915339,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((369,171,1,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(7479166181771014,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8536542108915339,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]),((369,174,9,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-7367152561767064,-6458161865649292),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,196,4,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6887147384266870),(0,2719696793371278),(-2152720621883098,0)]),((369,196,8,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-7489552473303650,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,241,0,0),[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(0,3537118876014220),(9518938776799473,10878787173485113),(-6114702946547210,-4305441243766195),(1359848396685639,2039772595028458),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-2152720621883098,0)]),((369,243,0,0),[(58951981266903670,61310060517579817),(210458573122846097,211342852841849652),(0,3537118876014220),(10198862975142293,10878787173485113),(-6449313193101434,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((369,243,1,0),[(58951981266903670,61310060517579817),(209574293403842542,210458573122846097),(0,3537118876014220),(10198862975142293,10878787173485113),(-6396440933476105,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((369,243,2,0),[(58951981266903670,61310060517579817),(210458573122846097,211342852841849652),(0,3537118876014220),(10198862975142293,10878787173485113),(-6203811529062333,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]),((369,243,3,0),[(58951981266903670,61310060517579817),(208690013684838987,209574293403842542),(0,3537118876014220),(10198862975142293,10878787173485113),(-6111693100844246,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]),((369,243,5,0),[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5250469383814216,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,245,0,0),[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6205919213687942,-4305441243766195),(1359848396685639,2039772595028458),(-5919981710178518,-5650891632443131),(0,2719696793371278),(-2152720621883098,0)]),((369,318,1,0),[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14468598510126792,-8679792605862739),(5439393586742556,8159090380113834),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L126S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L126S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L126S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L132S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L132S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L132S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L132S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L132S13O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L132S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L171S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L171S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L171S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L171S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L171S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L171S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L174S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L174S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L174S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L196S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L196S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L196S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L196S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L196S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L196S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L241S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L241S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L241S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L243S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L243S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L243S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L243S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L243S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L243S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L243S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L243S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L243S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L243S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L243S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L243S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L243S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L243S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L243S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L245S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L245S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L245S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L318S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L318S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L318S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0000
