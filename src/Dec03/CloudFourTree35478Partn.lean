import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35478
def cn00 : Cut := ⟨35478,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨12103489511014677,[0, 7, 8, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21671275672005888,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9626703548412081,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2895751440842603,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21745352896363588,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4015020969289096,[0, 9, 7, 8, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨35478,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨9758072161063416,[0, 2, 10, 11, 6]⟩,.terminal⟩,⟨⟨38658083110437775,[0, 7, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23641438766426744,[0, 7, 8, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35478,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (2719696793371278) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (2719696793371278) splitn0 arean00 arean01
def cn10 : Cut := ⟨35478,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨16973297026220510,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨167314922775271,[0, 7, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12520412839476368,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1174509741258808,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7575883220416844,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25941506547409506,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7704669740370626,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done .done) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨35478,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨9758072161063416,[0, 2, 10, 11, 6]⟩,.terminal⟩,⟨⟨38658083110437775,[0, 7, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23641438766426744,[0, 7, 8, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35478,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (2719696793371278) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (2719696793371278) splitn1 arean10 arean11
def cn : Cut := ⟨35478,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (8159090380113834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (8159090380113834) splitn arean0 arean1
end FifthStrict.CloudFourTree35478
