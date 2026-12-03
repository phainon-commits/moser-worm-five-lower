import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18609
def cn0 : Cut := ⟨18609,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨27968308260887308,[0, 2, 7, 1, 9, 5, 10, 11]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13131620882661238,[10, 0, 6, 2, 1, 9, 3]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10812748200801951,[2, 7, 1, 10, 4, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20144916693577437,[10, 0, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨18609,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨27968308260887308,[0, 2, 7, 1, 9, 5, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13131620882661238,[10, 0, 6, 2, 1, 9, 3]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10812748200801951,[2, 7, 1, 10, 4, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20144916693577437,[10, 0, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨18609,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree18609
