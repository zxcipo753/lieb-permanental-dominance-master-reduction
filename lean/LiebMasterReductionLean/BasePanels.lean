module

public import LiebMasterReductionLean.Gain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace BaseGain
open Real Balance Panels

def target (w : ℝ) := w^2+(1-w)^4
def lower (w : ℝ) :=
  (10*shape w+16*w)*(-log w) + 3*shape w*(-log (target w)) - 16*(1-w)
    + 16*shape w*(correction w-578/1000)

def tangent (c m n w : ℝ) :=
  (10*shape w+16*w)*(m+1-w/c) + 3*shape w*(n+1-target w/target c) - 16*(1-w)
    + 16*shape w*(correction w-578/1000)

theorem target_pos {w : ℝ} (hw : 0 < w) : 0 < target w := by
  unfold target
  positivity

theorem lower_tangent {w c m n : ℝ} (hw : 0 < w) (hc : 0 < c)
    (hm : m ≤ -log c) (hn : n ≤ -log (target c)) : tangent c m n w ≤ lower w := by
  have hs := shape_pos w
  have h₁ : m+1-w/c ≤ -log w := by linarith only [hm,Reveal.log_tangent hw hc]
  have h₂ : n+1-target w/target c ≤ -log (target w) := by
    linarith only [hn,Reveal.log_tangent (target_pos hw) (target_pos hc)]
  unfold tangent lower
  exact add_le_add (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) le_rfl) le_rfl

set_option maxHeartbeats 1500000 in
private theorem panel0 {w : ℝ} (hw : 0 < w) (hl : 0 ≤ w) (hh : w ≤ 25/302) :
    0 ≤ lower w := by
  have hm : 6369391/2000000 ≤ -log (25/604) := by
    apply log_cut (947298071/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 8353/50000 ≤ -log (target (25/604)) := by
    apply log_cut (26035127/5000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (25/604) (6369391/2000000) (8353/50000) w =
      (1334791159722272475438392183254074/2147951852436065673828125) * (w-0)^0 * (25/302-w)^7 +
      (480118459175925222436891008065099/126350108966827392578125) * (w-0)^1 * (25/302-w)^6 +
      (41724463974180063981192866518257213/4295903704872131347656250) * (w-0)^2 * (25/302-w)^5 +
      (34307737602572410539679071283522453/2577542222923278808593750) * (w-0)^3 * (25/302-w)^4 +
      (13355550059978576348102291559217909/1288771111461639404296875) * (w-0)^4 * (25/302-w)^3 +
      (28385385939294208659388778909495962/6443855557308197021484375) * (w-0)^5 * (25/302-w)^2 +
      (3644700800339659139908845353235641/4295903704872131347656250) * (w-0)^6 * (25/302-w)^1 +
      (7650963405164455055615230944859/252700217933654785156250) * (w-0)^7 * (25/302-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel1 {w : ℝ} (hw : 0 < w) (hl : 25/302 ≤ w) (hh : w ≤ 25/151) :
    0 ≤ lower w := by
  have hm : 10430429/5000000 ≤ -log (75/604) := by
    apply log_cut (315553703/5000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 126119/250000 ≤ -log (target (75/604)) := by
    apply log_cut (156412643/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (75/604) (10430429/5000000) (126119/250000) w =
      (2832816206963130672845087011929181/22992060264873504638671875) * (w-25/302)^0 * (25/151-w)^7 +
      (5918979247275563452450496740137109/7664020088291168212890625) * (w-25/302)^1 * (25/151-w)^6 +
      (46586913531625526619876189907142036/22992060264873504638671875) * (w-25/302)^2 * (25/151-w)^5 +
      (13143112843811426192112447001287322/4598412052974700927734375) * (w-25/302)^3 * (25/151-w)^4 +
      (10596305641301294759188472879631257/4598412052974700927734375) * (w-25/302)^4 * (25/151-w)^3 +
      (23655489381123965121980339374737451/22992060264873504638671875) * (w-25/302)^5 * (25/151-w)^2 +
      (5005995169996366774289878987131002/22992060264873504638671875) * (w-25/302)^6 * (25/151-w)^1 +
      (93087245432138333087282760299372/7664020088291168212890625) * (w-25/302)^7 * (25/151-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel2 {w : ℝ} (hw : 0 < w) (hl : 25/151 ≤ w) (hh : w ≤ 125/604) :
    0 ≤ lower w := by
  have hm : 262597/156250 ≤ -log (225/1208) := by
    apply log_cut (511640917/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 935379/1250000 ≤ -log (target (225/1208)) := by
    apply log_cut (9245273/400000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (225/1208) (262597/156250) (935379/1250000) w =
      (16362920597002595874003559128522068992/4324105760426044464111328125) * (w-25/151)^0 * (125/604-w)^7 +
      (11794257664535489050928345321487042816/480456195602893829345703125) * (w-25/151)^1 * (125/604-w)^6 +
      (32309429914606840098534644594840909248/480456195602893829345703125) * (w-25/151)^2 * (125/604-w)^5 +
      (86879689670380854613820966873072510144/864821152085208892822265625) * (w-25/151)^3 * (125/604-w)^4 +
      (76001293057815078864288401209032732544/864821152085208892822265625) * (w-25/151)^4 * (125/604-w)^3 +
      (64291338130525516777091694123653394944/1441368586808681488037109375) * (w-25/151)^5 * (125/604-w)^2 +
      (17249183061066796285523364524394832448/1441368586808681488037109375) * (w-25/151)^6 * (125/604-w)^1 +
      (5481022569521145863410764328154166392/4324105760426044464111328125) * (w-25/151)^7 * (125/604-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel3 {w : ℝ} (hw : 0 < w) (hl : 125/604 ≤ w) (hh : w ≤ 75/302) :
    0 ≤ lower w := by
  have hm : 14799501/10000000 ≤ -log (275/1208) := by
    apply log_cut (451952849/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 1794607/2000000 ≤ -log (target (275/1208)) := by
    apply log_cut (55302491/2000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (275/1208) (14799501/10000000) (1794607/2000000) w =
      (1224808928952749182408648056277188864/910681469948863983154296875) * (w-125/604)^0 * (75/302-w)^7 +
      (8065152688437929114407093711574848008/910681469948863983154296875) * (w-125/604)^1 * (75/302-w)^6 +
      (66534300508004941713680388898278685712/2732044409846591949462890625) * (w-125/604)^2 * (75/302-w)^5 +
      (19670315435213695610160390809441644784/546408881969318389892578125) * (w-125/604)^3 * (75/302-w)^4 +
      (1515739606011323533450517942777458424/49673534724483489990234375) * (w-125/604)^4 * (75/302-w)^3 +
      (13187238413006922810438112041403255544/910681469948863983154296875) * (w-125/604)^5 * (75/302-w)^2 +
      (3070987333725718292717790080873427808/910681469948863983154296875) * (w-125/604)^6 * (75/302-w)^1 +
      (226205713962944532582023912402529824/910681469948863983154296875) * (w-125/604)^7 * (75/302-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel4 {w : ℝ} (hw : 0 < w) (hl : 75/302 ≤ w) (hh : w ≤ 325/1208) :
    0 ≤ lower w := by
  have hm : 13521167/10000000 ≤ -log (625/2416) := by
    apply log_cut (413734091/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 4985971/5000000 ≤ -log (target (625/2416)) := by
    apply log_cut (306817843/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (625/2416) (13521167/10000000) (4985971/5000000) w =
      (343487063081686241096449237746878152704/5993517588501453399658203125) * (w-75/302)^0 * (325/1208-w)^7 +
      (2324714103963503869237480795442152112128/5993517588501453399658203125) * (w-75/302)^1 * (325/1208-w)^6 +
      (6636292395022069672651999637536864425984/5993517588501453399658203125) * (w-75/302)^2 * (325/1208-w)^5 +
      (6199872099837817307147781851367665475584/3596110553100872039794921875) * (w-75/302)^3 * (325/1208-w)^4 +
      (5665055746494717942913805954745859485184/3596110553100872039794921875) * (w-75/302)^4 * (325/1208-w)^3 +
      (15095996604873655399518418249576589364352/17980552765504360198974609375) * (w-75/302)^5 * (325/1208-w)^2 +
      (1433612874095927392629165684166954628128/5993517588501453399658203125) * (w-75/302)^6 * (325/1208-w)^1 +
      (165318771030205735435765527673885530904/5993517588501453399658203125) * (w-75/302)^7 * (325/1208-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel5 {w : ℝ} (hw : 0 < w) (hl : 325/1208 ≤ w) (hh : w ≤ 175/604) :
    0 ≤ lower w := by
  have hm : 12751557/10000000 ≤ -log (675/2416) := by
    apply log_cut (390651063/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 1320477/1250000 ≤ -log (target (675/2416)) := by
    apply log_cut (324729833/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (675/2416) (12751557/10000000) (1320477/1250000) w =
      (4304109192578778936039154028842424173064/152524918580602169036865234375) * (w-325/1208)^0 * (175/604-w)^7 +
      (10249135644153314725973662181263568196016/50841639526867389678955078125) * (w-325/1208)^1 * (175/604-w)^6 +
      (3394772099957775116353223827738317551072/5649071058540821075439453125) * (w-325/1208)^2 * (175/604-w)^5 +
      (29547315735206918258520110420752788701248/30504983716120433807373046875) * (w-325/1208)^3 * (175/604-w)^4 +
      (27732269603738070529280638938046528062848/30504983716120433807373046875) * (w-325/1208)^4 * (175/604-w)^3 +
      (25109412960708012725420057584899513544448/50841639526867389678955078125) * (w-325/1208)^5 * (175/604-w)^2 +
      (7226730696907041964312477750246623382016/50841639526867389678955078125) * (w-325/1208)^6 * (175/604-w)^1 +
      (2492271509987572100406150446037335409664/152524918580602169036865234375) * (w-325/1208)^7 * (175/604-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel6 {w : ℝ} (hw : 0 < w) (hl : 175/604 ≤ w) (hh : w ≤ 50/151) :
    0 ≤ lower w := by
  have hm : 365561/312500 ≤ -log (375/1208) := by
    apply log_cut (22434999/625000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 1414669/1250000 ≤ -log (target (375/1208)) := by
    apply log_cut (347486349/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (375/1208) (365561/312500) (1414669/1250000) w =
      (5919984245267136200805268720499688/327439758453845977783203125) * (w-175/604)^0 * (50/151-w)^7 +
      (663553244279304068252260994587170848/982319275361537933349609375) * (w-175/604)^1 * (50/151-w)^6 +
      (3136829229214990915684563515369359744/982319275361537933349609375) * (w-175/604)^2 * (50/151-w)^5 +
      (1271466572325986738595559512472715648/196463855072307586669921875) * (w-175/604)^3 * (50/151-w)^4 +
      (1341966946314955707353133465698458048/196463855072307586669921875) * (w-175/604)^4 * (50/151-w)^3 +
      (3773477647690421078960414136901041344/982319275361537933349609375) * (w-175/604)^5 * (50/151-w)^2 +
      (339878645932095945250796887426127616/327439758453845977783203125) * (w-175/604)^6 * (50/151-w)^1 +
      (89696096150489016036103925090366464/982319275361537933349609375) * (w-175/604)^7 * (50/151-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel7 {w : ℝ} (hw : 0 < w) (hl : 50/151 ≤ w) (hh : w ≤ 225/604) :
    0 ≤ lower w := by
  have hm : 10446321/10000000 ≤ -log (425/1208) := by
    apply log_cut (80294169/2500000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 12029991/10000000 ≤ -log (target (425/1208)) := by
    apply log_cut (23059909/625000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (425/1208) (10446321/10000000) (12029991/10000000) w =
      (597421585508672664545918847790186368/5183592125252246856689453125) * (w-50/151)^0 * (225/604-w)^7 +
      (7524950294463508732426351929703801376/5183592125252246856689453125) * (w-50/151)^1 * (225/604-w)^6 +
      (90862726792540329706161024363118898584/15550776375756740570068359375) * (w-50/151)^2 * (225/604-w)^5 +
      (35698384061234722919767413199378599928/3110155275151348114013671875) * (w-50/151)^3 * (225/604-w)^4 +
      (38819619032742190281668850174128305328/3110155275151348114013671875) * (w-50/151)^4 * (225/604-w)^3 +
      (39661702186716216356315688299455415728/5183592125252246856689453125) * (w-50/151)^5 * (225/604-w)^2 +
      (12744407450062652783125222228765810376/5183592125252246856689453125) * (w-50/151)^6 * (225/604-w)^1 +
      (1644810429457075130414908955649463168/5183592125252246856689453125) * (w-50/151)^7 * (225/604-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel8 {w : ℝ} (hw : 0 < w) (hl : 225/604 ≤ w) (hh : w ≤ 125/302) :
    0 ≤ lower w := by
  have hm : 583379/625000 ≤ -log (475/1208) := by
    apply log_cut (287476477/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 1237251/1000000 ≤ -log (target (475/1208)) := by
    apply log_cut (379261819/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (475/1208) (583379/625000) (1237251/1000000) w =
      (22004751219968816063869851988820664/65862948927593231201171875) * (w-225/604)^0 * (125/302-w)^7 +
      (3275424228530842387335926031086377376/1119670131769084930419921875) * (w-225/604)^1 * (125/302-w)^6 +
      (11336529333944912084031489689359742208/1119670131769084930419921875) * (w-225/604)^2 * (125/302-w)^5 +
      (12388869245031553710590813497451432288/671802079061450958251953125) * (w-225/604)^3 * (125/302-w)^4 +
      (4328433981968556986623239278084317456/223934026353816986083984375) * (w-225/604)^4 * (125/302-w)^3 +
      (39382386134923938916184277287730407344/3359010395307254791259765625) * (w-225/604)^5 * (125/302-w)^2 +
      (4272208951002092851041767107265994176/1119670131769084930419921875) * (w-225/604)^6 * (125/302-w)^1 +
      (1721961845539127960187991478309498944/3359010395307254791259765625) * (w-225/604)^7 * (125/302-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel9 {w : ℝ} (hw : 0 < w) (hl : 125/302 ≤ w) (hh : w ≤ 75/151) :
    0 ≤ lower w := by
  have hm : 7868029/10000000 ≤ -log (275/604) := by
    apply log_cut (242877841/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 3049177/2500000 ≤ -log (target (275/604)) := by
    apply log_cut (373974931/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (275/604) (7868029/10000000) (3049177/2500000) w =
      (2913401544559694827961843152497319/1236987776444435119628906250) * (w-125/302)^0 * (75/151-w)^7 +
      (11590897672471600655901914383642911/412329258814811706542968750) * (w-125/302)^1 * (75/151-w)^6 +
      (66773018389150474909081671411114662/618493888222217559814453125) * (w-125/302)^2 * (75/151-w)^5 +
      (8276571665278687757812684473862393/41232925881481170654296875) * (w-125/302)^3 * (75/151-w)^4 +
      (50227253291805938120438027108222483/247397555288887023925781250) * (w-125/302)^4 * (75/151-w)^3 +
      (4202478478824012057030524532807953/37484478074073791503906250) * (w-125/302)^5 * (75/151-w)^2 +
      (6275891050768140991111705850194893/206164629407405853271484375) * (w-125/302)^6 * (75/151-w)^1 +
      (583236055058484383299296376882574/206164629407405853271484375) * (w-125/302)^7 * (75/151-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel10 {w : ℝ} (hw : 0 < w) (hl : 75/151 ≤ w) (hh : w ≤ 175/302) :
    0 ≤ lower w := by
  have hm : 6197489/10000000 ≤ -log (325/604) := by
    apply log_cut (95904091/5000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 10934559/10000000 ≤ -log (target (325/604)) := by
    apply log_cut (10497901/312500000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (325/604) (6197489/10000000) (10934559/10000000) w =
      (874068626685622543415350821317001/276426242186069488525390625) * (w-75/151)^0 * (175/302-w)^7 +
      (16094150495354154437923967301547289/552852484372138977050781250) * (w-75/151)^1 * (175/302-w)^6 +
      (109584934406245993346090975321377509/1105704968744277954101562500) * (w-75/151)^2 * (175/302-w)^5 +
      (112470041517548758833257283526909409/663422981246566772460937500) * (w-75/151)^3 * (175/302-w)^4 +
      (4045471607686846229944722247149209/25516268509483337402343750) * (w-75/151)^4 * (175/302-w)^3 +
      (65745007325015058214542702826215688/829278726558208465576171875) * (w-75/151)^5 * (175/302-w)^2 +
      (19940027157259801194881394851377953/1105704968744277954101562500) * (w-75/151)^6 * (175/302-w)^1 +
      (1026624014240686804060000022424679/1105704968744277954101562500) * (w-75/151)^7 * (175/302-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel11 {w : ℝ} (hw : 0 < w) (hl : 175/302 ≤ w) (hh : w ≤ 375/604) :
    0 ≤ lower w := by
  have hm : 638187/1250000 ≤ -log (725/1208) := by
    apply log_cut (158280771/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 2381373/2500000 ≤ -log (target (725/1208)) := by
    apply log_cut (146642441/5000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (725/1208) (638187/1250000) (2381373/2500000) w =
      (3758416298744189085271137661859724672/11359230293325901031494140625) * (w-175/302)^0 * (375/604-w)^7 +
      (27058169572033170660847338852174232704/11359230293325901031494140625) * (w-175/302)^1 * (375/604-w)^6 +
      (241506361438712856625005388309086394336/34077690879977703094482421875) * (w-175/302)^2 * (375/604-w)^5 +
      (76896823100282129934648084657322518112/6815538175995540618896484375) * (w-175/302)^3 * (375/604-w)^4 +
      (70344492950374775588332005697528858112/6815538175995540618896484375) * (w-175/302)^4 * (375/604-w)^3 +
      (60829684929600817582236121959585318112/11359230293325901031494140625) * (w-175/302)^5 * (375/604-w)^2 +
      (16111889909359135983635450647049382704/11359230293325901031494140625) * (w-175/302)^6 * (375/604-w)^1 +
      (1564021918019929987643350350131629672/11359230293325901031494140625) * (w-175/302)^7 * (375/604-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel12 {w : ℝ} (hw : 0 < w) (hl : 375/604 ≤ w) (hh : w ≤ 775/1208) :
    0 ≤ lower w := by
  have hm : 4601187/10000000 ≤ -log (1525/2416) := by
    apply log_cut (71379173/5000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 4374277/5000000 ≤ -log (target (1525/2416)) := by
    apply log_cut (269689017/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (1525/2416) (4601187/10000000) (4374277/5000000) w =
      (9858077221433300012258907883211663438848/413183247819815158843994140625) * (w-375/604)^0 * (775/1208-w)^7 +
      (67001664370691063991532944480732559463936/413183247819815158843994140625) * (w-375/604)^1 * (775/1208-w)^6 +
      (191772534035455484947313109585138888087808/413183247819815158843994140625) * (w-375/604)^2 * (775/1208-w)^5 +
      (179313130588570374497326637602037311303808/247909948691889095306396484375) * (w-375/604)^3 * (775/1208-w)^4 +
      (163617339694700833114048230364364823039808/247909948691889095306396484375) * (w-375/604)^4 * (775/1208-w)^3 +
      (434026176497490359873053771867303332387424/1239549743459445476531982421875) * (w-375/604)^5 * (775/1208-w)^2 +
      (40825731694915560651116366735144297773936/413183247819815158843994140625) * (w-375/604)^6 * (775/1208-w)^1 +
      (4619634924839499492828466116723307975848/413183247819815158843994140625) * (w-375/604)^7 * (775/1208-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel13 {w : ℝ} (hw : 0 < w) (hl : 775/1208 ≤ w) (hh : w ≤ 1575/2416) :
    0 ≤ lower w := by
  have hm : 217913/500000 ≤ -log (3125/4832) := by
    apply log_cut (135272413/10000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 8350913/10000000 ≤ -log (target (3125/4832)) := by
    apply log_cut (257590343/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (3125/4832) (217913/500000) (8350913/10000000) w =
      (182895430654424894850716871859607365116928/112772233960533618927001953125) * (w-775/1208)^0 * (1575/2416-w)^7 +
      (1216746631609144231828316902653519336951296/112772233960533618927001953125) * (w-775/1208)^1 * (1575/2416-w)^6 +
      (10296821531732475770852516899906142257796864/338316701881600856781005859375) * (w-775/1208)^2 * (1575/2416-w)^5 +
      (3186863474394181875711953222047791442690688/67663340376320171356201171875) * (w-775/1208)^3 * (1575/2416-w)^4 +
      (2913965702925992304898797827746311756129088/67663340376320171356201171875) * (w-775/1208)^4 * (1575/2416-w)^3 +
      (2613536780827096382097691696227835763747488/112772233960533618927001953125) * (w-775/1208)^5 * (1575/2416-w)^2 +
      (761844098368974224629196552413074994765296/112772233960533618927001953125) * (w-775/1208)^6 * (1575/2416-w)^1 +
      (91900341384154042241814614400625331054728/112772233960533618927001953125) * (w-775/1208)^7 * (1575/2416-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
private theorem panel14 {w : ℝ} (hw : 0 < w) (hl : 1575/2416 ≤ w) (hh : w ≤ 100/151) :
    0 ≤ lower w := by
  have hm : 4199527/10000000 ≤ -log (3175/4832) := by
    apply log_cut (65188939/5000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 1010473/1250000 ≤ -log (target (3175/4832)) := by
    apply log_cut (249454183/10000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (3175/4832) (4199527/10000000) (1010473/1250000) w =
      (12003484480097822755963022660828599982020088/14709814277592910289764404296875) * (w-1575/2416)^0 * (100/151-w)^7 +
      (75777821321129609050485862242119294349311616/14709814277592910289764404296875) * (w-1575/2416)^1 * (100/151-w)^6 +
      (199086415283783101244383230521852567793102848/14709814277592910289764404296875) * (w-1575/2416)^2 * (100/151-w)^5 +
      (167326417625074962070140289636915294873550848/8825888566555746173858642578125) * (w-1575/2416)^3 * (100/151-w)^4 +
      (2589172098276592589299750546437459716456448/173056638559916591644287109375) * (w-1575/2416)^4 * (100/151-w)^3 +
      (279734147892645672364371473050329859370860544/44129442832778730869293212890625) * (w-1575/2416)^5 * (100/151-w)^2 +
      (16970457831234000273364767815942472542191616/14709814277592910289764404296875) * (w-1575/2416)^6 * (100/151-w)^1 +
      (720257864395966117506498406768062721163264/44129442832778730869293212890625) * (w-1575/2416)^7 * (100/151-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

theorem lower_nonneg {w : ℝ} (hw : 0 < w) (hu : w ≤ 100/151) : 0 ≤ lower w := by
  by_cases h0 : w ≤ 25/302
  · exact panel0 hw hw.le h0
  by_cases h1 : w ≤ 25/151
  · exact panel1 hw (le_of_not_ge h0) h1
  by_cases h2 : w ≤ 125/604
  · exact panel2 hw (le_of_not_ge h1) h2
  by_cases h3 : w ≤ 75/302
  · exact panel3 hw (le_of_not_ge h2) h3
  by_cases h4 : w ≤ 325/1208
  · exact panel4 hw (le_of_not_ge h3) h4
  by_cases h5 : w ≤ 175/604
  · exact panel5 hw (le_of_not_ge h4) h5
  by_cases h6 : w ≤ 50/151
  · exact panel6 hw (le_of_not_ge h5) h6
  by_cases h7 : w ≤ 225/604
  · exact panel7 hw (le_of_not_ge h6) h7
  by_cases h8 : w ≤ 125/302
  · exact panel8 hw (le_of_not_ge h7) h8
  by_cases h9 : w ≤ 75/151
  · exact panel9 hw (le_of_not_ge h8) h9
  by_cases h10 : w ≤ 175/302
  · exact panel10 hw (le_of_not_ge h9) h10
  by_cases h11 : w ≤ 375/604
  · exact panel11 hw (le_of_not_ge h10) h11
  by_cases h12 : w ≤ 775/1208
  · exact panel12 hw (le_of_not_ge h11) h12
  by_cases h13 : w ≤ 1575/2416
  · exact panel13 hw (le_of_not_ge h12) h13
  exact panel14 hw (le_of_not_ge h13) hu

theorem lower_identity {x : ℝ} (hx : 0 ≤ x) :
    let w := 1/(1+x)
    lower w = shape w * (16*(floorLarge x - cost x) - 3*log (1+radius x^2)) := by
  intro w
  have hw : 0 < w := by unfold w; positivity
  have hr := radius_nonneg hx
  have hd : 0 < 1+radius x := by positivity
  have he : shape w = w*(1+radius x) := by
    unfold shape w radius
    field_simp
    ring
  have hq : target w = w^2*(1+radius x^2) := by
    unfold target w radius
    field_simp
    ring
  have ht : w*(1+x) = 1 := one_div_mul_cancel (by positivity)
  have hlog : log w = -log (1+x) := by simp [w]
  rw [lower, hq, Real.log_mul (by positivity) (by positivity), Real.log_pow, hlog, he,
    floorLarge, cost]
  change _ = w * _ * (16*(log (1+x) - _ + correction w - _) - 3*_)
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [ht, congrArg (· * radius x) ht]

theorem large_gain {x : ℝ} (hx : 51/100 ≤ x) :
    3*log (1+radius x^2) ≤ 16*(floorLarge x - cost x) := by
  have hx0 : 0 ≤ x := by linarith
  have hw : 0 < 1/(1+x) := by positivity
  have hl := lower_nonneg hw ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [lower_identity hx0] at hl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hl (shape_pos _))

end BaseGain
end Lieb
