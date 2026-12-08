import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0060
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0060
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,9645,2,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4340219841528600),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,9645,4,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5239337926687236),(0,2719696793371278),(-2152720621883098,0)]),((625,9645,5,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5239337926687236),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,9645,6,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4340243620534632),(0,2719696793371278),(-2152720621883098,0)]),((625,9645,7,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4340243620534632),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,9645,12,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8537604958427399,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,14,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8471474822075031,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,16,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8471469778043448,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,17,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-1590828473942261),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,18,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1458148105464284),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,19,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-752664628156249),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,20,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-618026454848261),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,21,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-752668231035951),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,22,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-618032219455784),(0,5439393586742556),(-4305441243766195,0)]),((625,9649,10,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-656758132219588),(0,2719696793371278),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L9645S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L9645S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S3O0.localLedger at h
  simp at h
theorem linksP625L9645S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L9645S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L9645S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L9645S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L9645S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L9645S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L9645S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L9645S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S17O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L9645S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L9645S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S19O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L9645S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S20O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L9645S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S21O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L9645S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S22O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L9649S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9649S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9649S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0060
