import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0772
def c18818 : Cut := ⟨18818,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-2719696793371279),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f18818 : AnnotatedLeaf := [⟨⟨20468394814341419,[0, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10617489764256957,[9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16293429048733235,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨933544465401384,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10809377047509732,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12935358897685205,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18818 : CornerProof.Search := (.branch (2,1) (.branch (0,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done) .done)
def c18940 : Cut := ⟨18940,[(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-4305441243766195,-2152720621883098)]⟩
def f18940 : AnnotatedLeaf := [⟨⟨30672827679373258,[4, 0, 9, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1858067320029220,[8, 0, 5, 10, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨10408570443674219,[8, 0, 2, 1, 7]⟩,.terminal⟩,⟨⟨109137279008341,[4, 0, 5, 1]⟩,.terminal⟩,⟨⟨406164950643361,[8, 9, 6, 10, 1, 7]⟩,.terminal⟩,⟨⟨28602826365199534,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18940 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,1) (.branch (2,3) .done .done) .done)))
def c19007 : Cut := ⟨19007,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19007 : AnnotatedLeaf := [⟨⟨358363096038467,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1777684985987369,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37110340613870193,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7067600575565307,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20954521953928003,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4789082812538594,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t19007 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c19184 : Cut := ⟨19184,[(56593902016227524,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(10878787173485113,19037877553598947),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f19184 : AnnotatedLeaf := [⟨⟨427038739026495,[2, 10, 3, 6, 0]⟩,.terminal⟩,⟨⟨205575920482548,[0, 9, 8, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨1598093322171,[8, 10, 3, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29923104544186335,[0, 9, 8, 10, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨16683944691902572,[0, 7, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24816332049007813,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t19184 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done))))
def c19263 : Cut := ⟨19263,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19263 : AnnotatedLeaf := [⟨⟨11153951839359133,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15388802937755131,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7542616470644097,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18472822923498153,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15397297375162204,[0, 9, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4102102491509215,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t19263 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)
def c19281 : Cut := ⟨19281,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f19281 : AnnotatedLeaf := [⟨⟨10888163163506140,[2, 10, 1, 11, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨26284154510173704,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5888487569609953,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9290832500508272,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9759853722776482,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9946102571353383,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t19281 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done)
def c19285 : Cut := ⟨19285,[(60131020892241743,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-6799241983428197),(-4305441243766195,-1076360310941549),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f19285 : AnnotatedLeaf := [⟨⟨22485333636841552,[2, 7, 10, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨186124333054403,[0, 2, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨9564843607513291,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23174080585012774,[2, 7, 10, 1, 11, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8553400487443670,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8093811388062242,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19285 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,2) (.branch (0,0) .done .done) .done)) .done)
def c19296 : Cut := ⟨19296,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f19296 : AnnotatedLeaf := [⟨⟨1781954756944402,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1654026586793226,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6455758456657750,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25021471779851741,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19133315603116768,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18011066854564046,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19296 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c18818,c18940,c19007,c19184,c19263,c19281,c19285,c19296]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18818,t18818,c18818.box),(f18940,t18940,c18940.box),(f19007,t19007,c19007.box),(f19184,t19184,c19184.box),(f19263,t19263,c19263.box),(f19281,t19281,c19281.box),(f19285,t19285,c19285.box),(f19296,t19296,c19296.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18818 : FifthStrict.CornerKernel.rawCheck f18818 t18818 c18818.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18818 : StrictCut c18818 := physical c18818 f18818 t18818 check18818
theorem check18940 : FifthStrict.CornerKernel.rawCheck f18940 t18940 c18940.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18940 : StrictCut c18940 := physical c18940 f18940 t18940 check18940
theorem check19007 : FifthStrict.CornerKernel.rawCheck f19007 t19007 c19007.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19007 : StrictCut c19007 := physical c19007 f19007 t19007 check19007
theorem check19184 : FifthStrict.CornerKernel.rawCheck f19184 t19184 c19184.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19184 : StrictCut c19184 := physical c19184 f19184 t19184 check19184
theorem check19263 : FifthStrict.CornerKernel.rawCheck f19263 t19263 c19263.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19263 : StrictCut c19263 := physical c19263 f19263 t19263 check19263
theorem check19281 : FifthStrict.CornerKernel.rawCheck f19281 t19281 c19281.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19281 : StrictCut c19281 := physical c19281 f19281 t19281 check19281
theorem check19285 : FifthStrict.CornerKernel.rawCheck f19285 t19285 c19285.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19285 : StrictCut c19285 := physical c19285 f19285 t19285 check19285
theorem check19296 : FifthStrict.CornerKernel.rawCheck f19296 t19296 c19296.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19296 : StrictCut c19296 := physical c19296 f19296 t19296 check19296
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18818
  · exact area18940
  · exact area19007
  · exact area19184
  · exact area19263
  · exact area19281
  · exact area19285
  · exact area19296
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0772
