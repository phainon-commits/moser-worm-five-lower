import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19556
def cn00 : Cut := ⟨19556,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨5158103559328954,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1049672969562746,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6917273550700051,[6, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨4457349641334279,[4, 0, 5, 6, 7, 1, 3]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8036790924670009,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46438403392331894,[0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) (.branch (1,3) .done .done) (.branch (2,3) (.branch (1,3) .done .done) .done)))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨19556,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨5051912954060447,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1028063204134469,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6774866664776218,[6, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨4365585555781831,[4, 0, 5, 6, 7, 1, 3]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7871336376716307,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45482369433879079,[0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1483459848579581,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨19556,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨5158103559328954,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1049672969562746,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6917273550700051,[6, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨4457349641334279,[4, 0, 5, 6, 7, 1, 3]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8036790924670009,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46438403392331894,[0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) .done .done))
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨19556,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 2 (7074237752028440) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 2 (7074237752028440) splitn01 arean010 arean011
def cn0 : Cut := ⟨19556,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-4305441243766195) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-4305441243766195) splitn0 arean00 arean01
def cn1 : Cut := ⟨19556,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨5158103559328954,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1049672969562746,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6917273550700051,[6, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨4457349641334279,[4, 0, 5, 6, 7, 1, 3]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8036790924670009,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46438403392331894,[0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨19556,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (14148475504056880) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (14148475504056880) splitn arean0 arean1
end FifthStrict.CloudFourTree19556
