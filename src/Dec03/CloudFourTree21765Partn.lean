import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21765
def cn00 : Cut := ⟨21765,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4285263676283694)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨12711365873750713,[0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13786406440214704,[0, 6, 2, 7, 1, 9, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13742751355002878,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18185984748590301,[5, 0, 2, 1]⟩,.terminal⟩,⟨⟨13631085620369336,[0, 2, 1, 4, 10]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨21765,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4285263676283694)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨11068847652613838,[0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12004975238646294,[0, 6, 2, 7, 1, 9, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11966961110796397,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15836055432138098,[5, 0, 2, 1]⟩,.terminal⟩,⟨⟨11869724431673796,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨9311030172059509,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨21765,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4285263676283694)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (219301370312881648) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (219301370312881648) splitn0 arean00 arean01
def cn1 : Cut := ⟨21765,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4285263676283694,8570527352567388)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨11068847652613838,[0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12004975238646294,[0, 6, 2, 7, 1, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11966961110796397,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15836055432138098,[5, 0, 2, 1]⟩,.terminal⟩,⟨⟨11869724431673796,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨9311030172059509,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21765,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8570527352567388)]⟩
theorem splitn : WormCoverage.split cn.box 8 (4285263676283694) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (4285263676283694) splitn arean0 arean1
end FifthStrict.CloudFourTree21765
