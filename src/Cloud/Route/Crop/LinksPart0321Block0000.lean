import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0321Block0000
import Cloud.Route.Crop.Target0321
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0321Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((321,128,0,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-7240611500301119,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,128,1,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-7773456511509325,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,128,2,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8308872537672804,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,130,2,0),[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-7987868206024822,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,138,0,0),[(61310060517579817,63668139768255964),(198078657056796327,205152894808824767),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(-9722966071294181,-5439393586742557),(-7254654084227230,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,138,1,0),[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,14148475504056880),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-7780710549501123,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,138,2,0),[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,14148475504056880),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-1667508562637722),(-5439393586742557,0),(-4305441243766195,0)]),((321,138,5,0),[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,14148475504056880),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1343140582500049),(-5439393586742557,0),(-4305441243766195,0)]),((321,142,0,0),[(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8378771286193356,0),(-10878787173485114,0),(-8610882487532389,0)]),((321,228,0,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(-7816550555623708,-5439393586742557),(-4305441243766195,-2596708531579372),(-5439393586742557,0),(-3906134806980957,0)]),((321,228,2,0),[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-1063706276852548),(-5439393586742557,0),(-4305441243766195,0)]),((321,228,3,0),[(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-892759002484788),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0321.rows batchQueries = true := by native_decide
theorem linksP321L114S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L114S4O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L114S4O0.localLedger at h
  simp at h
theorem linksP321L114S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L114S6O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L114S6O0.localLedger at h
  simp at h
theorem linksP321L128S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L128S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L128S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP321L128S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L128S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L128S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP321L128S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L128S2O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L128S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP321L130S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L130S2O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L130S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP321L138S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L138S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L138S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP321L138S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L138S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L138S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP321L138S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L138S2O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L138S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP321L138S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L138S5O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L138S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP321L142S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L142S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L142S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP321L142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L142S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L142S1O0.localLedger at h
  simp at h
theorem linksP321L142S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L142S3O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L142S3O0.localLedger at h
  simp at h
theorem linksP321L228S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L228S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L228S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP321L228S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L228S2O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L228S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP321L228S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L228S3O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L228S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0321Block0000
