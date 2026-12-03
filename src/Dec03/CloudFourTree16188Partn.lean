import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16188
def cn00 : Cut := ⟨16188,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨3128989475941449,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2587278066017252,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4488085195028565,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10886054830362184,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨45346540292656832,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5620646177921649,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done .done) .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨16188,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨3128989475941449,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨2587278066017252,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 8 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal)) .terminal)⟩,⟨⟨4488085195028565,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10886054830362184,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨45346540292656832,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5620646177921649,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨16188,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-2152720621883098) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-2152720621883098) splitn0 arean00 arean01
def cn10 : Cut := ⟨16188,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨3128989475941449,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2587278066017252,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4488085195028565,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10886054830362184,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45346540292656832,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5620646177921649,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) (.branch (1,3) (.branch (2,0) .done .done) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨16188,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨3128989475941449,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2587278066017252,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 8 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal)) .terminal)⟩,⟨⟨4488085195028565,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10886054830362184,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45346540292656832,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5620646177921649,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) (.branch (1,3) .done .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨16188,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-2152720621883098) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-2152720621883098) splitn1 arean10 arean11
def cn : Cut := ⟨16188,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-8159090380113836) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-8159090380113836) splitn arean0 arean1
end FifthStrict.CloudFourTree16188
