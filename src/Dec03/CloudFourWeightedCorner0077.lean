import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0077
def c31994 : Cut := ⟨31994,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-12195499192219873,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]⟩
def f31994 : AnnotatedLeaf := [⟨⟨14263745327518019,[9, 2, 7, 3, 1, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32756324660334345,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25037524050075571,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31994 : CornerProof.Search := (.branch (2,1) .done .done)
def c32096 : Cut := ⟨32096,[(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f32096 : AnnotatedLeaf := [⟨⟨13749416595961769,[2, 6, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19512415000863543,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38795762441102622,[5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32096 : CornerProof.Search := (.branch (1,0) .done .done)
def c32134 : Cut := ⟨32134,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f32134 : AnnotatedLeaf := [⟨⟨14030101375066104,[0, 11, 6, 2, 12, 1, 8, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24855002427752873,[0, 11, 2, 7, 12, 1, 8, 5, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨33172490235108958,[0, 11, 6, 2, 7, 12, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t32134 : CornerProof.Search := (.branch (2,1) .done .done)
def c32151 : Cut := ⟨32151,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-11754959958974252,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4143536476874255)]⟩
def f32151 : AnnotatedLeaf := [⟨⟨30379907002368023,[5, 6, 1, 4, 9]⟩,.terminal⟩,⟨⟨5493825100645272,[9, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36183861934914639,[9, 2, 1, 7, 4]⟩,.terminal⟩]
def t32151 : CornerProof.Search := (.branch (1,0) .done .done)
def c32406 : Cut := ⟨32406,[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f32406 : AnnotatedLeaf := [⟨⟨20358987967873782,[2, 5, 1, 11, 4, 7, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨42534105736046711,[2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9164500334007442,[2, 3, 1, 11, 4, 7, 0]⟩,(.rotate 3 .terminal)⟩]
def t32406 : CornerProof.Search := (.branch (2,0) .done .done)
def c32486 : Cut := ⟨32486,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32486 : AnnotatedLeaf := [⟨⟨2824994120368344,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41686735193898925,[0, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27545864723660666,[0, 9, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32486 : CornerProof.Search := (.branch (1,3) .done .done)
def c32502 : Cut := ⟨32502,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,6458161865649291)]⟩
def f32502 : AnnotatedLeaf := [⟨⟨14712733673952557,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37567903344539339,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19776957019436038,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t32502 : CornerProof.Search := (.branch (2,3) .done .done)
def c32539 : Cut := ⟨32539,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32539 : AnnotatedLeaf := [⟨⟨1818730502983163,[4, 0, 2, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨46221123992024652,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24017739542920119,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t32539 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c31994,c32096,c32134,c32151,c32406,c32486,c32502,c32539]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31994,t31994,c31994.box),(f32096,t32096,c32096.box),(f32134,t32134,c32134.box),(f32151,t32151,c32151.box),(f32406,t32406,c32406.box),(f32486,t32486,c32486.box),(f32502,t32502,c32502.box),(f32539,t32539,c32539.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31994 : FifthStrict.CornerKernel.rawCheck f31994 t31994 c31994.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31994 : StrictCut c31994 := physical c31994 f31994 t31994 check31994
theorem check32096 : FifthStrict.CornerKernel.rawCheck f32096 t32096 c32096.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32096 : StrictCut c32096 := physical c32096 f32096 t32096 check32096
theorem check32134 : FifthStrict.CornerKernel.rawCheck f32134 t32134 c32134.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32134 : StrictCut c32134 := physical c32134 f32134 t32134 check32134
theorem check32151 : FifthStrict.CornerKernel.rawCheck f32151 t32151 c32151.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32151 : StrictCut c32151 := physical c32151 f32151 t32151 check32151
theorem check32406 : FifthStrict.CornerKernel.rawCheck f32406 t32406 c32406.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32406 : StrictCut c32406 := physical c32406 f32406 t32406 check32406
theorem check32486 : FifthStrict.CornerKernel.rawCheck f32486 t32486 c32486.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32486 : StrictCut c32486 := physical c32486 f32486 t32486 check32486
theorem check32502 : FifthStrict.CornerKernel.rawCheck f32502 t32502 c32502.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32502 : StrictCut c32502 := physical c32502 f32502 t32502 check32502
theorem check32539 : FifthStrict.CornerKernel.rawCheck f32539 t32539 c32539.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32539 : StrictCut c32539 := physical c32539 f32539 t32539 check32539
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31994
  · exact area32096
  · exact area32134
  · exact area32151
  · exact area32406
  · exact area32486
  · exact area32502
  · exact area32539
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0077
