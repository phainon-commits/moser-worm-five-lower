import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0108
def c17465 : Cut := ⟨17465,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17465 : AnnotatedLeaf := [⟨⟨14770535321528427,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29977462745592810,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15364788607009290,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11944807363797407,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t17465 : CornerProof.Search := (.branch (1,0) .done .done)
def c17709 : Cut := ⟨17709,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f17709 : AnnotatedLeaf := [⟨⟨40621614684334930,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9146839666227092,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12397226156111308,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9891913531254604,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 5 true (.side 3 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)))⟩]
def t17709 : CornerProof.Search := (.branch (1,3) .done .done)
def c17723 : Cut := ⟨17723,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f17723 : AnnotatedLeaf := [⟨⟨15474279343990666,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5093874546120805,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13954634187778225,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37534805960038238,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t17723 : CornerProof.Search := (.branch (2,0) .done .done)
def c17788 : Cut := ⟨17788,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17788 : AnnotatedLeaf := [⟨⟨2102443302436704,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22739188167863124,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27798503747733592,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19417458819894513,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17788 : CornerProof.Search := (.branch (2,1) .done .done)
def c17925 : Cut := ⟨17925,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17925 : AnnotatedLeaf := [⟨⟨31802056615258377,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2058966123933412,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6308226579394765,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31888344719341380,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t17925 : CornerProof.Search := (.branch (2,1) .done .done)
def c17939 : Cut := ⟨17939,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17939 : AnnotatedLeaf := [⟨⟨6263133670193130,[9, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨19864338545401599,[9, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨4030644929189588,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨41899476893143617,[0, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17939 : CornerProof.Search := (.branch (1,0) .done .done)
def c18135 : Cut := ⟨18135,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18135 : AnnotatedLeaf := [⟨⟨8295195277453269,[0, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21285017885795903,[0, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18739995620446612,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23737385254232150,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t18135 : CornerProof.Search := (.branch (1,3) .done .done)
def c18191 : Cut := ⟨18191,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-5974824024424844,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f18191 : AnnotatedLeaf := [⟨⟨41602632277955570,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1919095130205356,[0, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11457032143874509,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17078834485892498,[0, 9, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18191 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c17465,c17709,c17723,c17788,c17925,c17939,c18135,c18191]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17465,t17465,c17465.box),(f17709,t17709,c17709.box),(f17723,t17723,c17723.box),(f17788,t17788,c17788.box),(f17925,t17925,c17925.box),(f17939,t17939,c17939.box),(f18135,t18135,c18135.box),(f18191,t18191,c18191.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17465 : FifthStrict.CornerKernel.rawCheck f17465 t17465 c17465.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17465 : StrictCut c17465 := physical c17465 f17465 t17465 check17465
theorem check17709 : FifthStrict.CornerKernel.rawCheck f17709 t17709 c17709.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17709 : StrictCut c17709 := physical c17709 f17709 t17709 check17709
theorem check17723 : FifthStrict.CornerKernel.rawCheck f17723 t17723 c17723.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17723 : StrictCut c17723 := physical c17723 f17723 t17723 check17723
theorem check17788 : FifthStrict.CornerKernel.rawCheck f17788 t17788 c17788.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17788 : StrictCut c17788 := physical c17788 f17788 t17788 check17788
theorem check17925 : FifthStrict.CornerKernel.rawCheck f17925 t17925 c17925.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17925 : StrictCut c17925 := physical c17925 f17925 t17925 check17925
theorem check17939 : FifthStrict.CornerKernel.rawCheck f17939 t17939 c17939.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17939 : StrictCut c17939 := physical c17939 f17939 t17939 check17939
theorem check18135 : FifthStrict.CornerKernel.rawCheck f18135 t18135 c18135.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18135 : StrictCut c18135 := physical c18135 f18135 t18135 check18135
theorem check18191 : FifthStrict.CornerKernel.rawCheck f18191 t18191 c18191.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18191 : StrictCut c18191 := physical c18191 f18191 t18191 check18191
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17465
  · exact area17709
  · exact area17723
  · exact area17788
  · exact area17925
  · exact area17939
  · exact area18135
  · exact area18191
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0108
