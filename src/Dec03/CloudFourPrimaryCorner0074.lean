import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0074
def c446 : Cut := ⟨446,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3229080932824647,-2690900777353873),(0,5439393586742556),(0,4305441243766194)]⟩
def f446 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t446 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def c462 : Cut := ⟨462,[(56593902016227524,75458536021636699),(0,14148475504056880),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-531173995602466),(0,10878787173485113),(2152720621883097,3229080932824645)]⟩
def f462 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 12, 9, 7, 8, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t462 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def c497 : Cut := ⟨497,[(70742377520284405,75458536021636699),(153864671106618575,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5515835164801752),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8033976419297811,-4305441243766195)]⟩
def f497 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t497 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done)))
def c502 : Cut := ⟨502,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(-3000871650202767,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f502 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t502 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c504 : Cut := ⟨504,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-2227411200407171,0),(-8159090380113836,-5439393586742557),(0,2973540204784181)]⟩
def f504 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t504 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c505 : Cut := ⟨505,[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-3451686296358196,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f505 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t505 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c511 : Cut := ⟨511,[(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-5439393586742557,-400375771480760),(0,2791426885644304),(-5439393586742557,0),(0,4305441243766194)]⟩
def f511 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t511 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c530 : Cut := ⟨530,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(4305441243766194,7737455096376095),(-10878787173485114,-5439393586742557),(4305441243766194,7576774588006860),(-10878787173485114,-5439393586742557),(-2429206330782567,0)]⟩
def f530 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 1, 11, 4, 0]⟩,.terminal⟩]
def t530 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (2,0) .done .done) .done) .done)
def cuts : List Cut := [c446,c462,c497,c502,c504,c505,c511,c530]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f446,t446,c446.box),(f462,t462,c462.box),(f497,t497,c497.box),(f502,t502,c502.box),(f504,t504,c504.box),(f505,t505,c505.box),(f511,t511,c511.box),(f530,t530,c530.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check446 : FifthStrict.CornerKernel.rawCheck f446 t446 c446.box = true := check_of_batch batchCheckOK 0 rfl
theorem area446 : StrictCut c446 := physical c446 f446 t446 check446
theorem check462 : FifthStrict.CornerKernel.rawCheck f462 t462 c462.box = true := check_of_batch batchCheckOK 1 rfl
theorem area462 : StrictCut c462 := physical c462 f462 t462 check462
theorem check497 : FifthStrict.CornerKernel.rawCheck f497 t497 c497.box = true := check_of_batch batchCheckOK 2 rfl
theorem area497 : StrictCut c497 := physical c497 f497 t497 check497
theorem check502 : FifthStrict.CornerKernel.rawCheck f502 t502 c502.box = true := check_of_batch batchCheckOK 3 rfl
theorem area502 : StrictCut c502 := physical c502 f502 t502 check502
theorem check504 : FifthStrict.CornerKernel.rawCheck f504 t504 c504.box = true := check_of_batch batchCheckOK 4 rfl
theorem area504 : StrictCut c504 := physical c504 f504 t504 check504
theorem check505 : FifthStrict.CornerKernel.rawCheck f505 t505 c505.box = true := check_of_batch batchCheckOK 5 rfl
theorem area505 : StrictCut c505 := physical c505 f505 t505 check505
theorem check511 : FifthStrict.CornerKernel.rawCheck f511 t511 c511.box = true := check_of_batch batchCheckOK 6 rfl
theorem area511 : StrictCut c511 := physical c511 f511 t511 check511
theorem check530 : FifthStrict.CornerKernel.rawCheck f530 t530 c530.box = true := check_of_batch batchCheckOK 7 rfl
theorem area530 : StrictCut c530 := physical c530 f530 t530 check530
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area446
  · exact area462
  · exact area497
  · exact area502
  · exact area504
  · exact area505
  · exact area511
  · exact area530
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0074
