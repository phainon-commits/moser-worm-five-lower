import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0414Block0000
import Cloud.Route.Crop.Target0414
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0414Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((414,84,0,0),[(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20806024994661773,-16318180760227671),(1630167596831328,4305441243766194),(0,2719696793371278),(6237211665050792,8610882487532388)]),((414,84,1,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(733148549387017,4305441243766194),(0,2719696793371278),(5267266729560396,8610882487532388)]),((414,114,0,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(1688871477542147,4305441243766194),(0,2719696793371278),(8610882487532388,12382645013727358)]),((414,114,1,0),[(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20265343720101943,-16318180760227671),(3260072183444418,4305441243766194),(0,2719696793371278),(8610882487532388,11246757924351077)]),((414,114,2,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12759506230545721)]),((414,114,3,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(510179295003575,4305441243766194),(0,2719696793371278),(8610882487532388,12677404528474847)]),((414,114,4,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12790554406664784)]),((414,114,5,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(76189376480062,4305441243766194),(0,2719696793371278),(8610882487532388,12256721485842318)]),((414,114,6,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12701115079793027)]),((414,114,7,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(684781330540938,4305441243766194),(0,2719696793371278),(8610882487532388,12163194331660789)]),((414,297,0,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(225933468205408311,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8491168162525597),(-6799241983428197,-5439393586742557),(6695415096898870,8610882487532388),(0,1359848396685639),(1883630544147709,2152720621883097)]),((414,311,2,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(5575094609562603,8610882487532388),(0,1359848396685639),(0,2152720621883097)]),((414,329,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(5457825198721518,8610882487532388),(0,1359848396685639),(0,2152720621883097)]),((414,336,0,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(4305441243766194,5964031958565784),(-2719696793371279,0),(4531539959458702,6458161865649291),(1359848396685639,2719696793371278),(1614540466412322,2152720621883097)]),((414,336,1,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(4305441243766194,6157973531766986),(-2719696793371279,0),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(1614540466412322,2152720621883097)]),((414,770,1,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(5699511413156311,8610882487532388),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0414.rows batchQueries = true := by native_decide
theorem linksP414L84S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L84S0O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L84S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP414L84S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L84S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L84S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP414L114S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S0O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP414L114S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP414L114S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S2O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP414L114S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S3O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP414L114S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S4O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP414L114S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S5O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP414L114S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S6O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP414L114S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L114S7O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L114S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP414L297S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L297S0O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L297S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP414L311S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L311S2O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L311S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP414L329S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L329S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L329S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP414L336S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L336S0O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L336S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP414L336S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L336S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L336S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP414L770S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L770S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L770S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0414Block0000
