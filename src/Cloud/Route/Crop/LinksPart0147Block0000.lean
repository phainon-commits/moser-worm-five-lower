import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0147Block0000
import Cloud.Route.Crop.Target0147
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0147Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((147,508,0,0),[(70742377520284405,73100456770960552),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-20813745965862937,-16318180760227671),(-4305441243766195,-2128411271958461),(0,2719696793371278),(1183004829541741,4910244409532556)]),((147,508,1,0),[(70742377520284405,73100456770960552),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]),((147,508,2,0),[(70742377520284405,75458536021636699),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8195847319120553,-636359347923391),(0,2719696793371278),(0,6949454144679586)]),((147,508,3,0),[(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-799685090569758),(0,2719696793371278),(0,6949454144679586)]),((147,508,4,0),[(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-1393713484299629),(0,2719696793371278),(0,6949454144679586)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0147.rows batchQueries = true := by native_decide
theorem linksP147L265S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L265S0O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L265S0O0.localLedger at h
  simp at h
theorem linksP147L415S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L415S0O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L415S0O0.localLedger at h
  simp at h
theorem linksP147L415S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L415S1O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L415S1O0.localLedger at h
  simp at h
theorem linksP147L508S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S0O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP147L508S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S1O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP147L508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S2O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP147L508S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S3O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP147L508S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S4O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0147Block0000
