import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15584
def cn0 : Cut := ⟨15584,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 12]⟩,(.rotate 5 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15584,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨6164687576313750,[4, 7, 8, 10, 1, 11, 3]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13855528694855145,[0, 9, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8016258113458488,[8, 2, 5, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3881422586929478,[8, 1, 11, 4, 9]⟩,.terminal⟩,⟨⟨40139697066371073,[8, 2, 10, 1, 11, 6, 4, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15584,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree15584
