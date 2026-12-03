import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0614
def c17617 : Cut := ⟨17617,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17617 : AnnotatedLeaf := [⟨⟨20903243752346702,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨836405641327892,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25682880390758230,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3114905101725701,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3520751774382044,[0, 9, 6, 2, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17999407377387364,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17617 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
theorem check17617 : FifthStrict.CornerKernel.rawCheck f17617 t17617 c17617.box = true := by decide +kernel
theorem area17617 : StrictCut c17617 := physical c17617 f17617 t17617 check17617
def c17635 : Cut := ⟨17635,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17635 : AnnotatedLeaf := [⟨⟨3708390250139214,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1194868103593769,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1088173721138502,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16153397220396321,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19721046451358100,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30191718291302027,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17635 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
theorem check17635 : FifthStrict.CornerKernel.rawCheck f17635 t17635 c17635.box = true := by decide +kernel
theorem area17635 : StrictCut c17635 := physical c17635 f17635 t17635 check17635
def c17704 : Cut := ⟨17704,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f17704 : AnnotatedLeaf := [⟨⟨7120541138722184,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17484158956759001,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12466930853531115,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23002648002749170,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10744433699731169,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1238881386435294,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17704 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
theorem check17704 : FifthStrict.CornerKernel.rawCheck f17704 t17704 c17704.box = true := by decide +kernel
theorem area17704 : StrictCut c17704 := physical c17704 f17704 t17704 check17704
def c17708 : Cut := ⟨17708,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17708 : AnnotatedLeaf := [⟨⟨3933893701981269,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2537854989783591,[2, 7, 10, 1, 11, 8, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨43037245551553185,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10452418941250598,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1807864796070861,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10288316057288429,[0, 9, 6, 2, 7, 1, 11, 3, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t17708 : CornerProof.Search := (.branch (0,3) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)
theorem check17708 : FifthStrict.CornerKernel.rawCheck f17708 t17708 c17708.box = true := by decide +kernel
theorem area17708 : StrictCut c17708 := physical c17708 f17708 t17708 check17708
def c18056 : Cut := ⟨18056,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18056 : AnnotatedLeaf := [⟨⟨2565664246570388,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1860787638319340,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36135477206073209,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21018314953320822,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1708791295010774,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8768558698633400,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18056 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
theorem check18056 : FifthStrict.CornerKernel.rawCheck f18056 t18056 c18056.box = true := by decide +kernel
theorem area18056 : StrictCut c18056 := physical c18056 f18056 t18056 check18056
def c18073 : Cut := ⟨18073,[(61310060517579817,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-7534522176590841,-6458161865649292),(0,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f18073 : AnnotatedLeaf := [⟨⟨7726269892010233,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3747935461495165,[0, 9, 8, 2, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19162578283275743,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨1391295376950199,[2, 10, 11, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨16155880125069966,[0, 9, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23873634899126628,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18073 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
theorem check18073 : FifthStrict.CornerKernel.rawCheck f18073 t18073 c18073.box = true := by decide +kernel
theorem area18073 : StrictCut c18073 := physical c18073 f18073 t18073 check18073
def c18080 : Cut := ⟨18080,[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4722391703027558),(0,5439393586742556),(-1076360310941549,0)]⟩
def f18080 : AnnotatedLeaf := [⟨⟨19191334216108286,[0, 2, 1, 3, 11, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨405682020648119,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15056023329766243,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6435560929221701,[0, 8, 2, 1, 3, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10458698966291367,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20510294575892217,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18080 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
theorem check18080 : FifthStrict.CornerKernel.rawCheck f18080 t18080 c18080.box = true := by decide +kernel
theorem area18080 : StrictCut c18080 := physical c18080 f18080 t18080 check18080
def c18240 : Cut := ⟨18240,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,4079545190056917),(0,4305441243766194)]⟩
def f18240 : AnnotatedLeaf := [⟨⟨6172280062660057,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨99009512108716,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16713035406795649,[0, 8, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28330875096577683,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6846616933175574,[0, 8, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13895777026610253,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t18240 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,3) .done .done)))
theorem check18240 : FifthStrict.CornerKernel.rawCheck f18240 t18240 c18240.box = true := by decide +kernel
theorem area18240 : StrictCut c18240 := physical c18240 f18240 t18240 check18240
def cuts : List Cut := [c17617,c17635,c17704,c17708,c18056,c18073,c18080,c18240]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17617
  · exact area17635
  · exact area17704
  · exact area17708
  · exact area18056
  · exact area18073
  · exact area18080
  · exact area18240
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0614
