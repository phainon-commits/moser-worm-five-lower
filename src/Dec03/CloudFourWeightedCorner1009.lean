import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1009
def c10427 : Cut := ⟨10427,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(1768559438007110,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-12238635570170754,-11898673470999344),(-9687242798473938,-8610882487532389),(-4079545190056918,0),(-3229080932824647,-54113091394662)]⟩
def f10427 : AnnotatedLeaf := [⟨⟨2702734003389185,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨2062158349465853,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14565980601474161,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5381827783671972,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13372207917424955,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨33663800057307094,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨308885325194713,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t10427 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (0,0) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) (.branch (0,0) (.branch (1,0) .done .done) .done)))
theorem check10427 : FifthStrict.CornerKernel.rawCheck f10427 t10427 c10427.box = true := by decide +kernel
theorem area10427 : StrictCut c10427 := physical c10427 f10427 t10427 check10427
def c10783 : Cut := ⟨10783,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10783 : AnnotatedLeaf := [⟨⟨74386279304451,[2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3664164541510466,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7273263246117900,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15084129034032767,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18515816681914458,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8771879400797044,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨18673954854250847,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t10783 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (0,0) .done .done) .done) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done))
theorem check10783 : FifthStrict.CornerKernel.rawCheck f10783 t10783 c10783.box = true := by decide +kernel
theorem area10783 : StrictCut c10783 := physical c10783 f10783 t10783 check10783
def c11224 : Cut := ⟨11224,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11224 : AnnotatedLeaf := [⟨⟨11342291161950621,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨6055348673992604,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14478162498410663,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14058443802559144,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2644870458340037,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨17631878681861416,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨5846598760813449,[2, 10, 1, 3, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11224 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) (.branch (2,1) (.branch (0,3) (.branch (0,1) .done .done) .done) .done) (.branch (0,0) .done .done)) .done) .done)
theorem check11224 : FifthStrict.CornerKernel.rawCheck f11224 t11224 c11224.box = true := by decide +kernel
theorem area11224 : StrictCut c11224 := physical c11224 f11224 t11224 check11224
def c11885 : Cut := ⟨11885,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11885 : AnnotatedLeaf := [⟨⟨23096492210344465,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16753428227882332,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11307300282516179,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12942754384734100,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨100561776799481,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1703226431138413,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6153830724512962,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t11885 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) (.branch (0,1) .done .done) .done) (.branch (1,3) (.branch (0,1) .done .done) .done))))
theorem check11885 : FifthStrict.CornerKernel.rawCheck f11885 t11885 c11885.box = true := by decide +kernel
theorem area11885 : StrictCut c11885 := physical c11885 f11885 t11885 check11885
def c11891 : Cut := ⟨11891,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11891 : AnnotatedLeaf := [⟨⟨23096492210344465,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16753428227882332,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11307300282516179,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12942754384734100,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨100561776799481,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1703226431138413,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6153830724512962,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t11891 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) (.branch (0,0) .done .done))))
theorem check11891 : FifthStrict.CornerKernel.rawCheck f11891 t11891 c11891.box = true := by decide +kernel
theorem area11891 : StrictCut c11891 := physical c11891 f11891 t11891 check11891
def c12467 : Cut := ⟨12467,[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(448291909788161,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12467 : AnnotatedLeaf := [⟨⟨675411897760969,[0, 2, 12, 3, 8, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3866862193251187,[0, 2, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨23955609179497608,[0, 6, 3, 1, 4]⟩,.terminal⟩,⟨⟨11426399956245828,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨21231481564668938,[0, 6, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6959595314291701,[0, 2, 12, 9, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3942233932211701,[0, 2, 3, 1, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩]
def t12467 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) (.branch (2,0) (.branch (0,0) .done .done) .done) (.branch (0,3) (.branch (1,3) .done .done) .done))))
theorem check12467 : FifthStrict.CornerKernel.rawCheck f12467 t12467 c12467.box = true := by decide +kernel
theorem area12467 : StrictCut c12467 := physical c12467 f12467 t12467 check12467
def c13218 : Cut := ⟨13218,[(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f13218 : AnnotatedLeaf := [⟨⟨3540159402951497,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25377664284626641,[2, 10, 11, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨14583940812672926,[5, 1, 3, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨11325616890575056,[0, 2, 10, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11949023669797348,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3370202271983413,[5, 1, 3, 4, 12, 0, 8]⟩,.terminal⟩,⟨⟨1910986705321051,[0, 9, 2, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t13218 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (1,0) .done (.branch (2,3) (.branch (0,3) .done .done) (.branch (2,0) (.branch (1,3) .done .done) .done))) .done) .done)
theorem check13218 : FifthStrict.CornerKernel.rawCheck f13218 t13218 c13218.box = true := by decide +kernel
theorem area13218 : StrictCut c13218 := physical c13218 f13218 t13218 check13218
def c13385 : Cut := ⟨13385,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,11487992337671252),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f13385 : AnnotatedLeaf := [⟨⟨19913109555140327,[5, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨1569114638554872,[9, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨63056159390709,[4, 0, 2, 7, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨11412618364925322,[2, 7, 10, 1, 11, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨18421888311049326,[4, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12472543635703512,[2, 7, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8205263373163864,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t13385 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) (.branch (1,1) (.branch (1,3) .done .done) .done)))
theorem check13385 : FifthStrict.CornerKernel.rawCheck f13385 t13385 c13385.box = true := by decide +kernel
theorem area13385 : StrictCut c13385 := physical c13385 f13385 t13385 check13385
def cuts : List Cut := [c10427,c10783,c11224,c11885,c11891,c12467,c13218,c13385]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10427
  · exact area10783
  · exact area11224
  · exact area11885
  · exact area11891
  · exact area12467
  · exact area13218
  · exact area13385
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1009
