import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree10644
def cn0 : Cut := ⟨10644,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(0,8610882487532388),(-10878787173485114,0),(0,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨23805364772472886,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5296532633148524,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3400491033118910,[0, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5487200485737396,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 8 true (.side 3 true) (.cut 0 5 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨23469559234548761,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10448874705977830,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨149571172923625,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) (.branch (2,3) (.branch (1,2) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨10644,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(0,8610882487532388),(-10878787173485114,-5439393586742557),(6458161865649291,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨25767570524497779,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5733110139852782,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3680783443198281,[0, 8, 3, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25404085530099269,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11310144518317164,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨161899881962657,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,3) .done (.branch (1,2) (.branch (2,3) (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done) .done) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨10644,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨24984411453822794,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 3 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨5558862544219513,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5758973910948313,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24631973933618515,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10966392969767257,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨156979225551541,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (1,3) .done (.branch (1,2) (.branch (0,3) (.branch (2,0) (.branch (2,3) (.branch (1,0) .done .done) .done) .done) .done) .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨10644,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(0,8610882487532388),(-10878787173485114,0),(6458161865649291,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-5439393586742557) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-5439393586742557) splitn1 arean10 arean11
def cn : Cut := ⟨10644,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(0,8610882487532388),(-10878787173485114,0),(0,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 6 (6458161865649291) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (6458161865649291) splitn arean0 arean1
end FifthStrict.CloudFourTree10644
