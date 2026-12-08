import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0321Block0001
import Cloud.Route.Crop.Target0321
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0321Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((321,237,0,0),[(60720540704910780,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(6459279884256785,6799241983428195),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4507946862018804),(-2719696793371279,0),(-2152720621883098,0)]),((321,238,0,0),[(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(0,7074237752028440),(6459279884256785,6799241983428195),(-3767261088295421,-3498171010560034),(-5439393586742557,-2719696793371279),(-6458161865649292,-4480853927236483),(-2719696793371279,0),(-2152720621883098,0)]),((321,245,0,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-6302200409113601,-4305441243766195),(-4344541856018996,0),(-2576902060706168,0)]),((321,245,1,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-7760097754150633,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,245,2,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8143985306963635,-4305441243766195),(-4365935035112916,0),(-2648970463383202,0)]),((321,245,3,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8144017012305011,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,245,4,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-5809572182289843,-4305441243766195),(-4344541856018996,0),(-2576902060706168,0)]),((321,245,5,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-7574194205564362,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,245,6,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8115467072971244,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,245,7,0),[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-879721621995506),(-5439393586742557,0),(-4305441243766195,0)]),((321,245,8,0),[(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-1122208396300060),(-5439393586742557,0),(-4305441243766195,0)]),((321,248,0,0),[(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-7465913979579508,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]),((321,248,4,0),[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-7253594117018932,-4305441243766195),(-2719696793371279,0),(-4022708141463636,0)]),((321,248,5,0),[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2488015415580681),(-2719696793371279,0),(-4305441243766195,0)]),((321,248,6,0),[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,-2380610689363388),(-2719696793371279,0),(-4305441243766195,0)]),((321,249,3,0),[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2488015415580681),(-2719696793371279,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0321.rows batchQueries = true := by native_decide
theorem linksP321L237S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L237S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L237S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP321L238S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L238S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L238S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP321L245S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP321L245S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP321L245S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S2O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP321L245S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S3O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP321L245S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S4O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP321L245S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S5O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP321L245S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S6O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP321L245S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S7O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP321L245S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L245S8O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L245S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP321L248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L248S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP321L248S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L248S4O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L248S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP321L248S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L248S5O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L248S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP321L248S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L248S6O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L248S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP321L249S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L249S3O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L249S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0321Block0001
