import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0140
def c34601 : Cut := ⟨34601,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4151505326198910,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1314373749808228),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]⟩
def f34601 : AnnotatedLeaf := [⟨⟨11902009320377322,[9, 2, 1, 8, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨9970909541051535,[9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨6136438537191559,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨44048236639307518,[9, 6, 2, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩]
def t34601 : CornerProof.Search := (.branch (1,0) .done .done)
def c34642 : Cut := ⟨34642,[(56593902016227524,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34642 : AnnotatedLeaf := [⟨⟨17129734312996227,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8291928410607567,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29451469474828889,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17184461839495251,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t34642 : CornerProof.Search := (.branch (0,3) .done .done)
def c34781 : Cut := ⟨34781,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f34781 : AnnotatedLeaf := [⟨⟨6965199168287636,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1348655655923586,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨51919093496645239,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11824645717071473,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34781 : CornerProof.Search := (.branch (0,3) .done .done)
def c34998 : Cut := ⟨34998,[(63078619955586927,63668139768255964),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,339962099171409),(-2152720621883098,-1076360310941549)]⟩
def f34998 : AnnotatedLeaf := [⟨⟨2466382066059450,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24072491977274188,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14893890557752877,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30624829436841418,[0, 9, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t34998 : CornerProof.Search := (.branch (1,1) .done .done)
def c35011 : Cut := ⟨35011,[(66026219018932111,67205258644270184),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35011 : AnnotatedLeaf := [⟨⟨30014989259703853,[2, 7, 10, 1, 3, 8, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4523231574750941,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨9310150781181870,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28209222422291271,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t35011 : CornerProof.Search := (.branch (2,3) .done .done)
def c35077 : Cut := ⟨35077,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-10198862975142295),(-10763603109415486,-8610882487532389),(-2889677842956984,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f35077 : AnnotatedLeaf := [⟨⟨12977709379486711,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11477076404808040,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42476491798503309,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5126316455129874,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t35077 : CornerProof.Search := (.branch (2,3) .done .done)
def c35162 : Cut := ⟨35162,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(16318180760227669,21757574346970226),(-12817277685989690,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]⟩
def f35162 : AnnotatedLeaf := [⟨⟨55019949762457744,[0, 9, 2, 7, 11, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1814823035831268,[0, 9, 6, 2, 7, 11, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10683803863646904,[0, 2, 10, 11, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4539017375992018,[2, 7, 10, 8, 0]⟩,.terminal⟩]
def t35162 : CornerProof.Search := (.branch (1,0) .done .done)
def c35286 : Cut := ⟨35286,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f35286 : AnnotatedLeaf := [⟨⟨5159033989530013,[0, 2, 7, 1, 9, 8, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25077149601900938,[0, 2, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35722175166913173,[2, 7, 12, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6099235279583810,[2, 7, 1, 4, 11, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t35286 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c34601,c34642,c34781,c34998,c35011,c35077,c35162,c35286]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34601,t34601,c34601.box),(f34642,t34642,c34642.box),(f34781,t34781,c34781.box),(f34998,t34998,c34998.box),(f35011,t35011,c35011.box),(f35077,t35077,c35077.box),(f35162,t35162,c35162.box),(f35286,t35286,c35286.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34601 : FifthStrict.CornerKernel.rawCheck f34601 t34601 c34601.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34601 : StrictCut c34601 := physical c34601 f34601 t34601 check34601
theorem check34642 : FifthStrict.CornerKernel.rawCheck f34642 t34642 c34642.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34642 : StrictCut c34642 := physical c34642 f34642 t34642 check34642
theorem check34781 : FifthStrict.CornerKernel.rawCheck f34781 t34781 c34781.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34781 : StrictCut c34781 := physical c34781 f34781 t34781 check34781
theorem check34998 : FifthStrict.CornerKernel.rawCheck f34998 t34998 c34998.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34998 : StrictCut c34998 := physical c34998 f34998 t34998 check34998
theorem check35011 : FifthStrict.CornerKernel.rawCheck f35011 t35011 c35011.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35011 : StrictCut c35011 := physical c35011 f35011 t35011 check35011
theorem check35077 : FifthStrict.CornerKernel.rawCheck f35077 t35077 c35077.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35077 : StrictCut c35077 := physical c35077 f35077 t35077 check35077
theorem check35162 : FifthStrict.CornerKernel.rawCheck f35162 t35162 c35162.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35162 : StrictCut c35162 := physical c35162 f35162 t35162 check35162
theorem check35286 : FifthStrict.CornerKernel.rawCheck f35286 t35286 c35286.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35286 : StrictCut c35286 := physical c35286 f35286 t35286 check35286
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34601
  · exact area34642
  · exact area34781
  · exact area34998
  · exact area35011
  · exact area35077
  · exact area35162
  · exact area35286
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0140
