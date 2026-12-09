import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0965
def c17507 : Cut := ⟨17507,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17507 : AnnotatedLeaf := [⟨⟨724338859997533,[0, 9, 6, 7, 3, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨778422479836235,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨7787252154060667,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13716569357892362,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨27109408445354287,[0, 9, 6, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21941602740786848,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17507 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,2) (.branch (2,3) .done .done) .done) .done))) .done)
def c17726 : Cut := ⟨17726,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f17726 : AnnotatedLeaf := [⟨⟨11505129962386740,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨211350688343467,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1665937782477165,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31579114261260203,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1835775226121227,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25260286117339131,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17726 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (2,3) .done .done)))) (.branch (1,3) .done .done))
def c17890 : Cut := ⟨17890,[(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f17890 : AnnotatedLeaf := [⟨⟨21154502436958220,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15509427365563425,[0, 9, 2, 7, 10, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4705830129729069,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10905290244802639,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3977427149370202,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15805116711504379,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t17890 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,1) (.branch (2,1) (.branch (0,1) .done .done) .done) .done))) .done)
def c18054 : Cut := ⟨18054,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-11672074270280245,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f18054 : AnnotatedLeaf := [⟨⟨8303349747132010,[0, 8, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13174321321891043,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5193018651528291,[0, 8, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6374617780343941,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31763716066545829,[0, 9, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7248570470486818,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t18054 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) .done .done)))) .done))
def c18206 : Cut := ⟨18206,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f18206 : AnnotatedLeaf := [⟨⟨9065264488995852,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6349574818429023,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12205003660931069,[0, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8500503872351555,[0, 9, 7, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13707436994596777,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22229810202623656,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18206 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) (.branch (0,3) .done .done)))))
def c18566 : Cut := ⟨18566,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(0,4079545190056917),(-2152720621883098,0)]⟩
def f18566 : AnnotatedLeaf := [⟨⟨7357011175982165,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18116137347080074,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16117893651180299,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15028694190190667,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10180770376128882,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5257087297365846,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t18566 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) (.branch (0,3) (.branch (2,3) .done .done) .done))
def c18724 : Cut := ⟨18724,[(66026219018932111,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(-6799241983428197,-5439393586742557),(-6727251943384680,-6458161865649292),(-8159090380113836,-6799241983428197),(-7803612254326228,-7534522176590841),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f18724 : AnnotatedLeaf := [⟨⟨5045420343619428,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨27583633279192313,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8215689450287116,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16908678675228973,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1708027843093914,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12596144446506189,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t18724 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done))) .done) .done)
def c19008 : Cut := ⟨19008,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]⟩
def f19008 : AnnotatedLeaf := [⟨⟨180369669298976,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15567144113726375,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21668909761680655,[0, 9, 2, 10, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7804357033813845,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20540611563063965,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6296201896344116,[0, 9, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t19008 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done) .done)
def cuts : List Cut := [c17507,c17726,c17890,c18054,c18206,c18566,c18724,c19008]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17507,t17507,c17507.box),(f17726,t17726,c17726.box),(f17890,t17890,c17890.box),(f18054,t18054,c18054.box),(f18206,t18206,c18206.box),(f18566,t18566,c18566.box),(f18724,t18724,c18724.box),(f19008,t19008,c19008.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17507 : FifthStrict.CornerKernel.rawCheck f17507 t17507 c17507.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17507 : StrictCut c17507 := physical c17507 f17507 t17507 check17507
theorem check17726 : FifthStrict.CornerKernel.rawCheck f17726 t17726 c17726.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17726 : StrictCut c17726 := physical c17726 f17726 t17726 check17726
theorem check17890 : FifthStrict.CornerKernel.rawCheck f17890 t17890 c17890.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17890 : StrictCut c17890 := physical c17890 f17890 t17890 check17890
theorem check18054 : FifthStrict.CornerKernel.rawCheck f18054 t18054 c18054.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18054 : StrictCut c18054 := physical c18054 f18054 t18054 check18054
theorem check18206 : FifthStrict.CornerKernel.rawCheck f18206 t18206 c18206.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18206 : StrictCut c18206 := physical c18206 f18206 t18206 check18206
theorem check18566 : FifthStrict.CornerKernel.rawCheck f18566 t18566 c18566.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18566 : StrictCut c18566 := physical c18566 f18566 t18566 check18566
theorem check18724 : FifthStrict.CornerKernel.rawCheck f18724 t18724 c18724.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18724 : StrictCut c18724 := physical c18724 f18724 t18724 check18724
theorem check19008 : FifthStrict.CornerKernel.rawCheck f19008 t19008 c19008.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19008 : StrictCut c19008 := physical c19008 f19008 t19008 check19008
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17507
  · exact area17726
  · exact area17890
  · exact area18054
  · exact area18206
  · exact area18566
  · exact area18724
  · exact area19008
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0965
