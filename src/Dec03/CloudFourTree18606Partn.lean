import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18606
def cn0 : Cut := ⟨18606,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨18606,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨27968308260887308,[0, 2, 7, 1, 9, 5, 10, 11]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13131620882661238,[10, 0, 6, 2, 1, 9, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10812748200801951,[2, 7, 1, 10, 4, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20144916693577437,[10, 0, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨18606,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨27968308260887308,[0, 2, 7, 1, 9, 5, 10, 11]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13131620882661238,[10, 0, 6, 2, 1, 9, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10812748200801951,[2, 7, 1, 10, 4, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20144916693577437,[10, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨18606,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-4305441243766195) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-4305441243766195) splitn1 arean10 arean11
def cn : Cut := ⟨18606,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-16318180760227671) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-16318180760227671) splitn arean0 arean1
end FifthStrict.CloudFourTree18606
