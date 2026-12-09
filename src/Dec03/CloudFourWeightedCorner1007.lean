import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1007
def c21208 : Cut := ⟨21208,[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f21208 : AnnotatedLeaf := [⟨⟨11331757866243508,[4, 9, 8, 5, 10, 1, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17545679009905689,[4, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1152929936498279,[4, 9, 8, 5, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14031651506090801,[4, 9, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11514630168204259,[4, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16480945550985397,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21208 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (1,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)) .done) .done))
def c21572 : Cut := ⟨21572,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-6799241983428197),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]⟩
def f21572 : AnnotatedLeaf := [⟨⟨14138811308653119,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8156018933323987,[4, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨3357691419691457,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨14197497895600055,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19996223758461253,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12211350722198062,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21572 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) (.branch (1,0) .done (.branch (2,1) .done .done))) .done) .done)
def c25864 : Cut := ⟨25864,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f25864 : AnnotatedLeaf := [⟨⟨8580207930038412,[6, 2, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20574140846801553,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨16136184102332540,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10549702879702469,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12719566075264783,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3497792203788175,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t25864 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (2,3) .done .done) (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) (.branch (2,3) .done .done))) .done)
def c25992 : Cut := ⟨25992,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-4305441243766195),(-4079545190056918,-3399620991714099),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f25992 : AnnotatedLeaf := [⟨⟨16600674647918696,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨5696916624891922,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322485336069819,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4980678046554329,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16766837658496470,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17690001723996697,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t25992 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) (.branch (0,1) (.branch (0,3) .done .done) .done)) .done))
def c26182 : Cut := ⟨26182,[(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(0,7074237752028440),(5439393586742556,8159090380113834),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26182 : AnnotatedLeaf := [⟨⟨2434358232583496,[0, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6130413159372140,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10063157971140176,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15578421863336395,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26570054039331071,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11281188772164655,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t26182 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) (.branch (0,1) (.branch (0,0) (.branch (1,0) .done .done) (.branch (2,1) .done .done)) .done))
def c26655 : Cut := ⟨26655,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-9420366690315366,0),(-4305441243766195,0),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(0,4305441243766194)]⟩
def f26655 : AnnotatedLeaf := [⟨⟨3741495810941752,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨20126840429380513,[7, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨4981792983744406,[0, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1442316834439053,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23609712240149135,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨18155435739273074,[7, 1, 5, 12, 0]⟩,.terminal⟩]
def t26655 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) (.branch (1,0) .done (.branch (1,1) .done .done))) .done)
def c27885 : Cut := ⟨27885,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f27885 : AnnotatedLeaf := [⟨⟨4666039349840573,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24660558710033823,[2, 10, 3, 6, 4, 12, 0, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨9502463060124281,[8, 10, 1, 11, 6, 4, 12, 0, 9, 7]⟩,(.cut 1 6 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14737206378442876,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7521361361442970,[8, 10, 3, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10969965178043411,[2, 10, 3, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t27885 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done (.branch (0,0) (.branch (1,0) (.branch (0,1) .done .done) (.branch (0,1) .done .done)) .done)) .done) .done)
def c28939 : Cut := ⟨28939,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28939 : AnnotatedLeaf := [⟨⟨17669910319706664,[0, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11838933789395826,[0, 9, 5, 6, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13442704455745646,[0, 5, 6, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5427956965704826,[0, 9, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17215244627495472,[0, 9, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6462843879879499,[2, 10, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t28939 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) (.branch (1,3) (.branch (2,0) .done .done) .done) (.branch (1,3) .done .done))) .done))
def cuts : List Cut := [c21208,c21572,c25864,c25992,c26182,c26655,c27885,c28939]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21208,t21208,c21208.box),(f21572,t21572,c21572.box),(f25864,t25864,c25864.box),(f25992,t25992,c25992.box),(f26182,t26182,c26182.box),(f26655,t26655,c26655.box),(f27885,t27885,c27885.box),(f28939,t28939,c28939.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21208 : FifthStrict.CornerKernel.rawCheck f21208 t21208 c21208.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21208 : StrictCut c21208 := physical c21208 f21208 t21208 check21208
theorem check21572 : FifthStrict.CornerKernel.rawCheck f21572 t21572 c21572.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21572 : StrictCut c21572 := physical c21572 f21572 t21572 check21572
theorem check25864 : FifthStrict.CornerKernel.rawCheck f25864 t25864 c25864.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25864 : StrictCut c25864 := physical c25864 f25864 t25864 check25864
theorem check25992 : FifthStrict.CornerKernel.rawCheck f25992 t25992 c25992.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25992 : StrictCut c25992 := physical c25992 f25992 t25992 check25992
theorem check26182 : FifthStrict.CornerKernel.rawCheck f26182 t26182 c26182.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26182 : StrictCut c26182 := physical c26182 f26182 t26182 check26182
theorem check26655 : FifthStrict.CornerKernel.rawCheck f26655 t26655 c26655.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26655 : StrictCut c26655 := physical c26655 f26655 t26655 check26655
theorem check27885 : FifthStrict.CornerKernel.rawCheck f27885 t27885 c27885.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27885 : StrictCut c27885 := physical c27885 f27885 t27885 check27885
theorem check28939 : FifthStrict.CornerKernel.rawCheck f28939 t28939 c28939.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28939 : StrictCut c28939 := physical c28939 f28939 t28939 check28939
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21208
  · exact area21572
  · exact area25864
  · exact area25992
  · exact area26182
  · exact area26655
  · exact area27885
  · exact area28939
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1007
