import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0812
def c10633 : Cut := ⟨10633,[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10633 : AnnotatedLeaf := [⟨⟨28939040902027419,[0, 8, 1, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨22833902808455210,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20284650327445306,[9, 8, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t10633 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (2,0) .done .done) .done) .done)) .done)
def c10863 : Cut := ⟨10863,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10863 : AnnotatedLeaf := [⟨⟨37749748609429394,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21057893811825253,[0, 6, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13249951616673287,[0, 9, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10863 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))))
def c10868 : Cut := ⟨10868,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10868 : AnnotatedLeaf := [⟨⟨29472177530318696,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11209532106579954,[0, 6, 7, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31375884401029284,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t10868 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,1) (.branch (0,3) (.branch (0,1) .done .done) .done) .done)) .done)
def c11118 : Cut := ⟨11118,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11118 : AnnotatedLeaf := [⟨⟨38449983988048459,[0, 9, 8, 2, 5, 10, 1, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33352034950366654,[2, 10, 1, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨255575099512821,[0, 9, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11118 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done))
def c11297 : Cut := ⟨11297,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11297 : AnnotatedLeaf := [⟨⟨19542213213441043,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22539954468583761,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨29975426355903131,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11297 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))) .done)
def c11388 : Cut := ⟨11388,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2285581854922109),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f11388 : AnnotatedLeaf := [⟨⟨30508576140758691,[0, 2, 1, 9, 8, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨6311310794843003,[2, 7, 1, 5, 10, 11, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35237707102326241,[0, 6, 2, 7, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11388 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done) .done)
def c11413 : Cut := ⟨11413,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-310697933972737),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f11413 : AnnotatedLeaf := [⟨⟨29864742330663339,[2, 1, 9, 8, 5, 10, 11, 0]⟩,.terminal⟩,⟨⟨11243330937236226,[0, 2, 7, 12, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30949520770028369,[2, 7, 12, 1, 3, 4, 10, 11, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t11413 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done))
def c11444 : Cut := ⟨11444,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11444 : AnnotatedLeaf := [⟨⟨37742766084451931,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16314777624176446,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18000050329299557,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11444 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (1,3) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done))
def cuts : List Cut := [c10633,c10863,c10868,c11118,c11297,c11388,c11413,c11444]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10633,t10633,c10633.box),(f10863,t10863,c10863.box),(f10868,t10868,c10868.box),(f11118,t11118,c11118.box),(f11297,t11297,c11297.box),(f11388,t11388,c11388.box),(f11413,t11413,c11413.box),(f11444,t11444,c11444.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10633 : FifthStrict.CornerKernel.rawCheck f10633 t10633 c10633.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10633 : StrictCut c10633 := physical c10633 f10633 t10633 check10633
theorem check10863 : FifthStrict.CornerKernel.rawCheck f10863 t10863 c10863.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10863 : StrictCut c10863 := physical c10863 f10863 t10863 check10863
theorem check10868 : FifthStrict.CornerKernel.rawCheck f10868 t10868 c10868.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10868 : StrictCut c10868 := physical c10868 f10868 t10868 check10868
theorem check11118 : FifthStrict.CornerKernel.rawCheck f11118 t11118 c11118.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11118 : StrictCut c11118 := physical c11118 f11118 t11118 check11118
theorem check11297 : FifthStrict.CornerKernel.rawCheck f11297 t11297 c11297.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11297 : StrictCut c11297 := physical c11297 f11297 t11297 check11297
theorem check11388 : FifthStrict.CornerKernel.rawCheck f11388 t11388 c11388.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11388 : StrictCut c11388 := physical c11388 f11388 t11388 check11388
theorem check11413 : FifthStrict.CornerKernel.rawCheck f11413 t11413 c11413.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11413 : StrictCut c11413 := physical c11413 f11413 t11413 check11413
theorem check11444 : FifthStrict.CornerKernel.rawCheck f11444 t11444 c11444.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11444 : StrictCut c11444 := physical c11444 f11444 t11444 check11444
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10633
  · exact area10863
  · exact area10868
  · exact area11118
  · exact area11297
  · exact area11388
  · exact area11413
  · exact area11444
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0812
