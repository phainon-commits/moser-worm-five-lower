import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0570
def c10871 : Cut := ⟨10871,[(66026219018932111,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f10871 : AnnotatedLeaf := [⟨⟨9158576542100601,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23644064040747703,[2, 7, 10, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1796537482798884,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10627050211091671,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26831365761189074,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10871 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))
def c10945 : Cut := ⟨10945,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10945 : AnnotatedLeaf := [⟨⟨1695824603021243,[6, 2, 10, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2764634503086715,[2, 10, 1, 5, 4, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3078370241108904,[9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨63449370619730735,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1069394070980337,[6, 2, 1, 8, 12, 0]⟩,.terminal⟩]
def t10945 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c11044 : Cut := ⟨11044,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11044 : AnnotatedLeaf := [⟨⟨2377130235513762,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27192353509505782,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23864406819472526,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5131964185235379,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13491739288200485,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11044 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def c11250 : Cut := ⟨11250,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11250 : AnnotatedLeaf := [⟨⟨3691185775295533,[5, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19100588177725658,[2, 10, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32352684431318200,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2914323631377457,[5, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨13998812022211086,[4, 12, 2, 7, 1]⟩,.terminal⟩]
def t11250 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done))
def c11259 : Cut := ⟨11259,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11259 : AnnotatedLeaf := [⟨⟨9456171099986494,[4, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨29746497692344545,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨153968343484602,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12840557549068304,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19860399353043989,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t11259 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c11279 : Cut := ⟨11279,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11279 : AnnotatedLeaf := [⟨⟨2797700654924510,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24547941866414926,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11248470528437046,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18238816211801997,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨15224664776349454,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t11279 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def c11309 : Cut := ⟨11309,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11309 : AnnotatedLeaf := [⟨⟨19831864453915511,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7974301338360246,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22185596217197140,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4409726015867107,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17656106012587930,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11309 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done)
def c11382 : Cut := ⟨11382,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11382 : AnnotatedLeaf := [⟨⟨11889903440308178,[0, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12278632975210152,[0, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32667830729096365,[0, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13654131740888874,[0, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨1567095152424365,[0, 9, 2, 7, 1, 4, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t11382 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c10871,c10945,c11044,c11250,c11259,c11279,c11309,c11382]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10871,t10871,c10871.box),(f10945,t10945,c10945.box),(f11044,t11044,c11044.box),(f11250,t11250,c11250.box),(f11259,t11259,c11259.box),(f11279,t11279,c11279.box),(f11309,t11309,c11309.box),(f11382,t11382,c11382.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10871 : FifthStrict.CornerKernel.rawCheck f10871 t10871 c10871.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10871 : StrictCut c10871 := physical c10871 f10871 t10871 check10871
theorem check10945 : FifthStrict.CornerKernel.rawCheck f10945 t10945 c10945.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10945 : StrictCut c10945 := physical c10945 f10945 t10945 check10945
theorem check11044 : FifthStrict.CornerKernel.rawCheck f11044 t11044 c11044.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11044 : StrictCut c11044 := physical c11044 f11044 t11044 check11044
theorem check11250 : FifthStrict.CornerKernel.rawCheck f11250 t11250 c11250.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11250 : StrictCut c11250 := physical c11250 f11250 t11250 check11250
theorem check11259 : FifthStrict.CornerKernel.rawCheck f11259 t11259 c11259.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11259 : StrictCut c11259 := physical c11259 f11259 t11259 check11259
theorem check11279 : FifthStrict.CornerKernel.rawCheck f11279 t11279 c11279.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11279 : StrictCut c11279 := physical c11279 f11279 t11279 check11279
theorem check11309 : FifthStrict.CornerKernel.rawCheck f11309 t11309 c11309.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11309 : StrictCut c11309 := physical c11309 f11309 t11309 check11309
theorem check11382 : FifthStrict.CornerKernel.rawCheck f11382 t11382 c11382.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11382 : StrictCut c11382 := physical c11382 f11382 t11382 check11382
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10871
  · exact area10945
  · exact area11044
  · exact area11250
  · exact area11259
  · exact area11279
  · exact area11309
  · exact area11382
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0570
